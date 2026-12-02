"""Exact finite physical Hausdorff brackets for the minimal design. Python standard library."""
from fractions import Fraction as F
from math import prod, sqrt
from pathlib import Path
import json


def multiply(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def monic(nodes):
    p = [F(1)]
    for u in nodes:
        p = multiply(p, [-u, F(1)])
    return p


def evaluate(p, u):
    return sum(a*u**i for i, a in enumerate(p))


def positive_definite(mat):
    work = [row.copy() for row in mat]
    for j in range(len(work)):
        pivot = work[j][j]
        if pivot <= 0:
            return False
        for k in range(j+1, len(work)):
            factor = work[k][j]/pivot
            for l in range(j+1, len(work)):
                work[k][l] -= factor*work[j][l]
    return True


def bracket(r, h, lam, interior_query):
    u = F(1, 2)
    offsets = {1: [F(0)], 2: [-h, h*h], 3: [-h, h*h, h*h+h**3]}[r]
    weights = {1: [F(1)], 2: [h*h, 1-h*h], 3: [h**3, h, 1-h-h**3]}[r]
    nodes = [u+x for x in offsets]
    z = nodes[-1]+h**(r+2) if interior_query else u+2*h
    if interior_query and r > 1:
        z = nodes[-1]-min(h**(r+2), (nodes[-1]-nodes[-2])/2)
    m = 2*r
    P = monic(nodes)
    lag = []
    for i,x in enumerate(nodes):
        p = monic(nodes[:i]+nodes[i+1:])
        lag.append([v/evaluate(p, x) for v in p])
    at_query = [evaluate(p,z) for p in lag]
    omega = 1/sum(a*a/w for a,w in zip(at_query,weights))
    beta = lam/(1-lam)
    a = lam*omega
    delta = beta*omega*evaluate(P,z)**2
    # Lower: integrate a single globally nonnegative polynomial Q squared.
    Q = P.copy()
    for i,p in enumerate(lag):
        coeff = beta*omega*evaluate(P,z)*at_query[i]/weights[i]
        for j,v in enumerate(p):
            Q[j] += coeff*v
    gap = a*evaluate(Q,z)**2 - sum(w*evaluate(Q,x)**2 for w,x in zip(weights,nodes))
    assert gap == delta
    dual = multiply(Q,Q)[1:]
    # Upper: truncated moments of the residual after placing the compulsory atom.
    c = monic([u]*m)[1:]
    sigma = [F(j+1) for j in range(m)]
    design_norm = sum(s*w*w for s,w in zip(sigma,c))
    direction = [0]+[s*w for s,w in zip(sigma,c)]
    baseline = [sum(w*x**j for w,x in zip(weights,nodes))-a*z**j for j in range(m+1)]
    low, high = F(1,4), F(3,4)
    def physical(mult):
        t = mult*delta/design_norm
        moments = [p+t*d for p,d in zip(baseline,direction)]
        hankel = [[moments[i+j] for j in range(r+1)] for i in range(r+1)]
        loc = [[-moments[i+j+2]+(high+low)*moments[i+j+1]-high*low*moments[i+j]
                for j in range(r)] for i in range(r)]
        return positive_definite(hankel) and positive_definite(loc)
    # The boundary of an interval of feasible multipliers is sufficient.
    lower, upper = F(0), F(1)
    for _ in range(40):
        if physical(upper):
            break
        upper *= F(9,8)
    assert physical(upper)
    for _ in range(52):
        mid = (lower+upper)/2
        if physical(mid):
            upper = mid
        else:
            lower = mid
    assert physical(upper)
    lower_sq = design_norm/sum(s*v*v for s,v in zip(sigma,dual))
    assert lower_sq <= upper**2
    return dict(r=r,h=str(h),lambda_value=str(lam),query_mode="near-site" if interior_query else "exterior",
                omega=str(omega),delta=str(delta),certified_lower_ratio_squared=str(lower_sq),
                certified_upper_ratio=str(upper),lower_display=sqrt(float(lower_sq)),upper_display=float(upper))


if __name__ == "__main__":
    rows = [bracket(r,F(1,k),lam,near) for r in (1,2,3) for k in (64,256,1024)
            for lam in (F(1,4),F(1,2),F(3,4)) for near in (True,False)]
    out = Path(__file__).with_name("high_order_results.json")
    out.write_text(json.dumps(rows,indent=2)+"\n", encoding="utf-8")
    for r in (1,2,3):
        print(r, [(v["lower_display"],v["upper_display"]) for v in rows if v["r"]==r and
                  v["h"]=="1/1024" and v["lambda_value"]=="1/2"])

