"""Finite-sample multinomial likelihood inversion for the two fixed histograms."""
import argparse
import json
import math
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from scipy.optimize import brentq, minimize
from scipy.special import gammaln

from optics import ALPHA, STEP, data, exp_enclose, positive


def log_predictive_bounds(counts):
    # Dirichlet(1/2) mixture likelihood of a particular sequence in ten categories.
    # Each Decimal natural logarithm is rounded to nearest; expand by one ulp.
    n = sum(counts)
    with localcontext() as ctx:
        ctx.prec = 64
        values = [(24,1),(math.factorial(n+4),-1),(4,-n)]
        for c in counts:
            values.extend([(math.factorial(2*c),1),(math.factorial(c),-1)])
        intervals = []
        for value,multiplier in values:
            q = Decimal(value).ln()
            intervals.append(sorted([multiplier * q.next_minus(), multiplier * q.next_plus()]))
        # Absolute guard dominates <100 rounding errors on terms below 10^7 at 64 digits.
        tol = Decimal("1e-47")
        return sum(p[0] for p in intervals)-tol, sum(p[1] for p in intervals)+tol


def log_e_bounds(log_q, counts, probabilities):
    with localcontext() as ctx:
        ctx.prec = 64
        log_l = sum(Decimal(c) * (Decimal(p.numerator).ln() - Decimal(p.denominator).ln())
                    for c,p in zip(counts,probabilities))
        # All integer inputs here have fewer than 1000 digits, N<10^5.
        assert max(v.bit_length() for p in probabilities for v in (p.numerator,p.denominator)) < 3300
        guard=Decimal("1e-47")
        return log_q[0]-log_l-guard, log_q[1]-log_l+guard


def numeric_candidate(mass, counts, edges):
    x1,x2 = map(float,edges)
    j = np.arange(10)
    n=sum(counts)
    odd=x1**j
    even=x2**j
    def score(params):
        u,x=params
        r=(1-mass)*(u*odd+(1-u)*even) + mass*x**j
        z=sum(r)
        log_l=counts@np.log(r/z)
        deriv=counts/r - n/z
        return -log_l, -np.array([deriv@((1-mass)*(odd-even)),deriv@(mass*j*x**(j-1))])
    res=minimize(score,[.4,.8],bounds=[(0,1),(x1,x2)],jac=True,method="L-BFGS-B",
                 options={"ftol":1e-15,"gtol":1e-9,"maxiter":200})
    return float(-res.fun), list(res.x)


def certify(counts, mass, log_q, params):
    a0,a1=exp_enclose(STEP)
    b0,b1=exp_enclose(STEP/8)
    u,y=(F(round(v*10**10),10**10) for v in params)
    assert a1<y<b0 and 0<u<1
    xs=(a0,y,b1)
    ws=((1-mass)*u,mass,(1-mass)*(1-u))
    r=[sum(w*x**j for w,x in zip(ws,xs)) for j in range(10)]
    p=[v/sum(r) for v in r]
    log_min,log_max=log_e_bounds(log_q,counts,p)
    n=sum(counts)
    score=[F(c)/v-n for c,v in zip(counts,p)]
    def val(x):
        return sum(z*x**j for j,z in enumerate(score))
    slope=max(F(0),val(y)-val(a0))
    # Round slope and score upwards where needed. A coefficientwise dominance
    # bound holds since x is nonnegative on the entire physical interval.
    slope=F(round(slope*10**8),10**8)
    coarse=[F(math.ceil(v*10**9),10**9) for v in score]
    for gap in map(F,["0.00001","0.0001","0.001","0.01","0.1","1"]):
        cert=[gap-k for k in coarse]
        def test(l,h,indicator):
            return positive([cert[0]+slope*(indicator-mass)]+cert[1:],l,h)
        if test(F(0),a1,0) and test(a1,b0,1) and test(b0,F(1),0):
            break
    else:
        raise ValueError("Likelihood tangent failed continuum positivity")
    # For any law nu with interior mass <= mass, E[U(X)]/E[Z(X)] <= gap.
    # Concavity then gives sup log L <= log L(p) + gap.
    with localcontext() as ctx:
        ctx.prec=64
        ctx.rounding=ROUND_FLOOR
        # Every allowed gap is an exactly representable base-ten decimal.
        all_log_min=log_min - Decimal(gap.numerator)/Decimal(gap.denominator)
    return {"mass":str(mass),"nodes":list(map(str,xs)),"weights":list(map(str,ws)),
            "log_e_witness_lower":str(log_min),"log_e_witness_upper":str(log_max),
            "log_e_lower_all_laws_mass_at_most":str(all_log_min),
            "score_majorant_coefficients":list(map(str,coarse)),
            "mass_multiplier":str(slope),"tangent_error_nats":str(gap)}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source-dir",type=Path,required=True)
    result={}
    for budget,row in data(ap.parse_args().source_dir).items():
        counts=np.array(row)
        n=sum(row)
        alpha=18*ALPHA
        log_crit=-math.log(float(alpha))
        edges=(exp_enclose(STEP)[0],exp_enclose(STEP/8)[1])
        log_q=gammaln(5)-gammaln(n+5)+sum(gammaln(counts+.5)-gammaln(.5))
        def loss(mass):
            return log_q - numeric_candidate(mass,counts,edges)[0]-log_crit
        # Look for the smallest crossing; rigorous bounds below cover all measures.
        grid=np.linspace(0,.99,50)
        slot=next(i for i in range(1,len(grid)) if loss(grid[i])<0 and loss(grid[i-1])>0)
        root=brentq(loss,grid[slot-1],grid[slot],xtol=1e-9)
        log_q_int=log_predictive_bounds(row)
        units=10**4
        ends=[F(math.floor(root*units)-1,units),F(math.ceil(root*units)+1,units)]
        certs=[certify(row,m,log_q_int,numeric_candidate(float(m),counts,edges)[1]) for m in ends]
        # 64-digit log evaluation; compare with a decimal guard on log(1/alpha).
        with localcontext() as ctx:
            ctx.prec=55
            crit=Decimal(alpha.denominator).ln()-Decimal(alpha.numerator).ln()
            assert Decimal(certs[0]["log_e_lower_all_laws_mass_at_most"]) > crit+Decimal("1e-45")
            assert Decimal(certs[1]["log_e_witness_upper"]) < crit-Decimal("1e-45")
        result[budget]={"joint_per_budget_alpha":str(alpha),"retained_count":n,
                        "sharp_minimum_bracket":list(map(str,ends)),"critical_log_e":str(crit),
                        "lower_and_upper_certificates":certs}
        print(budget,[float(z) for z in ends],[c["tangent_error_nats"] for c in certs],flush=True)
    Path(__file__).with_name("optics_joint_results.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")


if __name__=="__main__":
    main()
