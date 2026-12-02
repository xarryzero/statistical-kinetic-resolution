"""Exact regression in raw reading coordinates. Run directly from the repository root."""
from fractions import Fraction as F
from pathlib import Path
import json
ROOT = Path(__file__).resolve().parents[1]

def dot(x, y):
    return sum(a*b for a,b in zip(x,y))

def solve(A, b):
    rows = [list(row)+[rhs] for row,rhs in zip(A,b)]
    for i in range(len(b)):
        j = next(j for j in range(i,len(b)) if rows[j][i])
        rows[i],rows[j] = rows[j],rows[i]
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for j in range(len(b)):
            if i != j:
                rows[j] = [a-rows[j][i]*v for a,v in zip(rows[j],rows[i])]
    return [row[-1] for row in rows]

def run():
    corr = [[F(1),F(7,8),F(17,32)],[F(7,8),F(1),F(7,8)],[F(17,32),F(7,8),F(1)]]
    epsilons = [F(1,2),F(1,317),F(1,318),F(1,10**6),F(1,10**12)]
    rows = []
    for lam in [F(1,9),F(1,2),F(8,9)]:
        beta = lam/(1-lam)
        for h in [sgn*F(1,d) for d in [2**10,2**16,2**22] for sgn in [-1,1]]:
            u = -beta*h-3*beta*h*h/(1-lam)
            H = lambda y: y*y*(1-4*y)
            p=(lam*H(h)+(1-lam)*H(u))/(H(u)+F(1,4))
            atoms = [(h,lam),(F(1,2),p),(u,1-lam-p)]
            assert all(-F(1,2)<y<=F(1,2) and w>0 for y,w in atoms)
            assert sum(w for _,w in atoms)==1
            residual = [sum(w*(y+F(1,2))**j for y,w in atoms)-F(1,2)**j for j in (1,2,3)]
            assert dot(residual,[-4,7,-4])==0
            s=-beta*h
            phi=lambda y:(1-2*y)*(y-s)**2
            # Expand the dual polynomial independently at x = exp(-k) = y+1/2.
            samples=[phi(F(x)-F(1,2)) for x in [0,1,2,3]]
            dual=solve([[F(x)**j for j in range(4)] for x in [0,1,2,3]],samples)[1:]
            numerator=lam*phi(h)-phi(F(0))
            assert numerator>0
            for e in epsilons:
                cov=[[(1-e)*corr[i][j]+e*(i==j) for j in range(3)] for i in range(3)]
                upper=dot(residual,solve(cov,residual))
                lower=numerator**2/dot(dual,[dot(row,dual) for row in cov])
                assert lower<=upper
                b2=[-1,1,0];b3=[F(3,4),F(-3,2),1]
                mult=lambda v:[dot(row,v) for row in cov]
                U,V,S=dot(b2,mult(b2)),dot(b2,mult(b3)),dot(b3,mult(b3))
                classical=1+max(0,abs(V)-2*S)**2/(U*S-V**2)
                exact=1+max(0,1-317*e)**2/(16*e*(81+83*e))
                assert classical==exact and (classical>1)==(e<F(1,317))
                normalizer=(4*beta*h*h)**2
                rows.append(dict(lam=str(lam),h=str(h),eps=str(e),
                                 squared_lower_over_limit=float(lower/normalizer),
                                 squared_upper_over_limit=float(upper/normalizer)))
    best=[x for x in rows if x["eps"]=="1/1000000000000" and abs(F(x["h"]))==F(1,2**22)]
    out=dict(exact_cases=len(rows),certified="Rational positive laws, zero null projection, lower <= upper and exact covariance inflation in every case.",
             smallest_scale_squared_envelope=[min(x["squared_lower_over_limit"] for x in best),max(x["squared_upper_over_limit"] for x in best)],cells=rows)
    return json.dumps(out,indent=2)+"\n"

if __name__=="__main__":
    text=run()
    path=ROOT/"reviews/round3/joint-redteam.json"
    import sys
    if "--check" in sys.argv:
        assert path.read_text(encoding="utf-8")==text
    else:
        path.write_text(text,encoding="utf-8")
    print(json.loads(text)["exact_cases"], json.loads(text)["smallest_scale_squared_envelope"])
