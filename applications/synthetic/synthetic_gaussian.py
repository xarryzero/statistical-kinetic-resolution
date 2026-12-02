"""Synthetic held-out Gaussian testing and scalar-budget design comparisons.
Usage: python synthetic_gaussian.py. Requires NumPy and SciPy.
"""
from pathlib import Path
from csv import DictWriter
import math
import numpy as np
from scipy.optimize import brentq
from scipy.stats import norm, chi2, binomtest

DEST = Path(__file__).resolve().parent
K = math.log(2)
ALPHA = 0.05
TARGET_POWER = 0.80
ANCHOR = 0.5
SEED = 20261129
N_CAL = 40000
N_HOLD = 40000

def write_table(path, rows):
    with (DEST / path).open("w", encoding="utf-8", newline="") as f:
        out = DictWriter(f, fieldnames=list(rows[0]))
        out.writeheader()
        out.writerows(rows)

def worst_pair(times, cov, h):
    """Construct tangent two-atom law; primal and global supporting lower bound."""
    t1, t2 = times
    p = t2/t1
    x0 = math.exp(-t1*K)
    z = math.exp(-t1*(K+h))
    T = lambda x: np.array([x, x**p])
    y0 = T(x0)
    precision = np.linalg.inv(cov)
    def residual(x):
        return ANCHOR*T(z)+(1-ANCHOR)*T(x)-y0
    def stationarity(x):
        return np.array([1., p*x**(p-1)]) @ precision @ residual(x)
    x = brentq(stationarity, x0, 1, xtol=1e-15, rtol=1e-15)
    delta = residual(x)
    d_upper = np.sqrt(delta @ precision @ delta)
    b = np.array([-p*x**(p-1), 1.])
    b /= np.sqrt(b @ cov @ b)
    # b.T( T(v)-T(x) ) >= 0 by convexity of v^p on [0,1].
    d_lower = b @ delta
    assert d_lower > 0 and abs(d_upper-d_lower) < 3e-12 * d_upper + 3e-15
    mu_b = np.exp(-K*np.array(times))
    B = np.column_stack([-np.array(times)*mu_b, np.array(times)**2*mu_b/2])
    c = np.linalg.solve(B.T, [0., 1.])
    gamma = 1 / np.sqrt(c @ cov @ c)
    return y0, delta, b, d_upper, gamma, x

def gof_squared(y, precision):
    """Exact scalar minimization in survival-parameter x using all cubic roots."""
    y1, y2 = y[:,0], y[:,1]
    a, b, c = precision[0,0], precision[0,1], precision[1,1]
    offset = b/(2*c)
    lin = (a-2*b*y1-2*c*y2)/(2*c)
    const = (-a*y1-b*y2)/(2*c)
    p = lin-3*offset**2
    q = 2*offset**3-offset*lin+const
    disc = (q/2)**2+(p/3)**3
    def dist(x):
        u, v = x-y1, x*x-y2
        return a*u*u+2*b*u*v+c*v*v
    best = np.minimum(dist(0.), dist(1.))
    def add(indices, vals):
        vals = np.clip(vals,0,1)
        u = vals-y1[indices]
        v = vals*vals-y2[indices]
        best[indices] = np.minimum(best[indices], a*u*u+2*b*u*v+c*v*v)
    one = disc > 0
    root = np.sqrt(disc[one])
    add(one, np.cbrt(-q[one]/2+root)+np.cbrt(-q[one]/2-root)-offset)
    many = ~one
    radius = np.sqrt(np.maximum(-p[many]/3,0))
    if np.any(many):
        ar = np.divide(-q[many], 2*radius**3, out=np.zeros_like(radius), where=radius>0)
        angle = np.arccos(np.clip(ar,-1,1))/3
        for shift in (0, 2*np.pi/3, 4*np.pi/3):
            add(many, 2*radius*np.cos(angle+shift)-offset)
    return best

def detected(outcome):
    count = int(np.count_nonzero(outcome))
    ci = binomtest(count,len(outcome)).proportion_ci(0.95, method="exact")
    return count/len(outcome), ci.low, ci.high

def required(d):
    return math.ceil(((norm.isf(ALPHA)+norm.ppf(TARGET_POWER))/d)**2)

def main():
    tests=[]
    perf=[]
    rng=np.random.default_rng(SEED)
    for rho in (-0.60,0.,0.70):
        sd=(0.10,0.09)
        cov = np.array([[sd[0]**2,rho*sd[0]*sd[1]],[rho*sd[0]*sd[1],sd[1]**2]])
        W = np.linalg.inv(cov)
        for h in (0.06,0.20,0.35):
            y0, delta, b, d, gamma, x = worst_pair((1,2),cov,h)
            n = required(d)
            sig = cov/n
            calibration = rng.multivariate_normal(y0,sig,size=N_CAL)
            cutoff = np.sort(gof_squared(calibration,W)*n)[math.ceil((1-ALPHA)*(N_CAL+1))-1]
            tests.append(dict(rho=rho,h=h,N_vectors=n,physical_extra_rate=-math.log(x),
                              gamma=gamma,distance=d,distance_over_leading=d/(gamma*h*h),
                              power_benchmark=norm.cdf(np.sqrt(n)*d-norm.isf(ALPHA))))
            for kind, mean in (("simple_null",y0),("least_favourable_alt",y0+delta)):
                y=rng.multivariate_normal(mean,sig,size=N_HOLD)
                centered=y-y0
                outcomes={
                    "matched_one_sided":centered@b*np.sqrt(n)>norm.isf(ALPHA),
                    "known_reference_omnibus": n*np.einsum("ij,jk,ik->i",centered,W,centered)>chi2.isf(ALPHA,2),
                    "one_rate_LS_GOF": n*gof_squared(y,W)>cutoff,
                }
                for name, arr in outcomes.items():
                    estimate,lo,hi=detected(arr)
                    perf.append(dict(rho=rho,h=h,N_vectors=n,truth=kind,method=name,
                                     reject_rate=estimate,exact_MC_95_low=lo,exact_MC_95_high=hi))
    write_table("synthetic_distances.csv",tests)
    write_table("synthetic_power.csv",perf)
    designs=[]
    u=brentq(lambda u:u*math.tanh(u/2)-2,2,3)
    w=(u+math.sqrt(u*u-4))/2
    opt=((1-1/w)/K,(1+w)/K)
    for scheme,times in (("grid_1_2_best_allocation",(1,2)),("optimal_design",opt)):
        scale=np.exp(K*np.array(times))/np.array(times)
        p=scale/sum(scale)
        cov=np.diag(0.1**2/p)
        for h in (0.015,0.06,0.20):
            _,_,_,d,gamma,_=worst_pair(times,cov,h)
            designs.append(dict(design=scheme,t1=times[0],t2=times[1],p1=p[0],p2=p[1],h=h,
                                gamma=gamma,D=d,D_over_leading=d/(gamma*h*h),
                                nominal_scalar_budget=required(d)))
    write_table("synthetic_design.csv",designs)
    print(f"seed {SEED}; {len(tests)} scenarios; {len(perf)} power rows; {len(designs)} design rows")
    print("power ranges:")
    for method in ("matched_one_sided","known_reference_omnibus","one_rate_LS_GOF"):
        for truth in ("simple_null","least_favourable_alt"):
            vals=[r["reject_rate"] for r in perf if r["truth"]==truth and r["method"]==method]
            print(method,truth,min(vals),max(vals))
    for row in designs:
        print(row["design"],row["h"],row["gamma"],row["nominal_scalar_budget"])

if __name__=="__main__":
    main()

