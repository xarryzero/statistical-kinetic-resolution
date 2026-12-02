"""Exact witnesses for fixed marginal variances as covariance becomes singular.

Standard library only. Bounds in the output are squared distances normalized
by (4 beta h^2)^2. Decimals in the summary are illustrative.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import math

ROOT = Path(__file__).resolve().parent
C = ((Q(1), Q(7,8), Q(17,32)),(Q(7,8),Q(1),Q(7,8)),(Q(17,32),Q(7,8),Q(1)))
b1, b2, b3 = (1,0,0), (-1,1,0), (Q(3,4),Q(-3,2),1)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def mv(a,v):
    return [dot(row,v) for row in a]

def quad(a,v):
    return dot(v,mv(a,v))

def solve(a,b):
    m = [list(row)+[y] for row,y in zip(a,b)]
    for i in range(3):
        piv = m[i][i]
        assert piv > 0
        m[i] = [z/piv for z in m[i]]
        for j in range(3):
            if i != j:
                c = m[j][i]
                m[j] = [x-c*y for x,y in zip(m[j],m[i])]
    return [row[-1] for row in m]

def covariance(e):
    return [[(1-e)*v+e*int(i==j) for j,v in enumerate(row)] for i,row in enumerate(C)]

bs = [x-2*y for x,y in zip(b2,b3)]
g = [x-4*y for x,y in zip(b2,b3)]
R = [a/quad(C,bs) for a in mv(C,bs)]
assert mv(C,g)==[0]*3 and quad(C,bs)==Q(1,16)
assert [dot(b,R) for b in (b2,b3)]==[2,Q(1,2)]

def verify(frac,h,e):
    beta = frac/(1-frac)
    delta = beta*h*h
    s, l = -beta*h, Q(1,2)
    S = covariance(e)
    U,V,T = quad(S,b2),dot(b2,mv(S,b3)),quad(S,b3)
    det = U*T - V**2
    assert det==e*(81+83*e)/64 and T==(1+243*e)/64 and V==(1-37*e)/16
    assert 1+max(0,abs(V)-2*T)**2/det==1+max(0,1-317*e)**2/(16*e*(81+83*e))
    def companion(p):
        return (delta*R[0]-frac*h-p*l)/(1-frac-p)
    def H(y):
        return y*y*(1-4*y)
    def equation(p):
        return frac*H(h)+p*H(l)+(1-frac-p)*H(companion(p))
    lo, hi = Q(0), 8*delta
    assert hi<1-frac and equation(lo)>0>equation(hi)
    for _ in range(105):
        mid = (lo+hi)/2
        if equation(mid)>0:
            lo = mid
        else:
            hi = mid
    p = (lo+hi)/2
    u = companion(p)
    assert -l<u<l and 0<p<1-frac
    def raw(y):
        return [(l+y)**j-l**j for j in (1,2,3)]
    m = [frac*a+p*b+(1-frac-p)*c for a,b,c in zip(raw(h),raw(l),raw(u))]
    upper = dot(m,solve(S,m))
    psi = lambda y:(1-2*y)*(y-s)**2
    b = [(-2*s-2*s*s)*x+(1+4*s)*y-2*z for x,y,z in zip(b1,b2,b3)]
    assert all(psi(y)-psi(0)==dot(b,raw(y)) for y in (h,l,u))
    support = frac*psi(h)-psi(0)
    assert support>0
    lower = support**2/quad(S,b)
    den=(4*delta)**2
    assert 0<lower<=upper
    return dict(fraction=str(frac),h=str(h),epsilon=str(e),p=str(p),u=str(u),
                squared_lower=str(lower/den),squared_upper=str(upper/den),
                lower=math.sqrt(lower/den),upper=math.sqrt(upper/den))

def main():
    cases=[verify(f,h,e) for f,n,sgn,k in product((Q(1,4),Q(1,2),Q(3,4)),
              (128,512,2048),(-1,1),(2,8)) for h in [Q(sgn,n)] for e in [h**k]]
    assert all(abs(row[a]-1)<0.03 for row in cases if abs(Q(row["h"]))==Q(1,2048) for a in ("lower","upper"))
    data=dict(method="rational primal spectrum and nonnegative cubic dual test",cases=cases)
    (ROOT/"r2_fixed_results.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    for row in cases:
        if row["fraction"]=="1/2" and Q(row["h"])>0:
            print(row["h"],row["epsilon"],round(row["lower"],8),round(row["upper"],8))
if __name__=="__main__":
    main()