"""Exact rational interval checks of a finite-displacement active-set transition.
Taylor law in math/r2-cubic-finite.tex. All final signs use rational endpoints.
"""
from fractions import Fraction as F
from pathlib import Path
import json


class Interval:
    def __init__(self,a,b=None):
        self.a,self.b=F(a),F(a if b is None else b)
        assert self.a<=self.b
    def __add__(self,other):
        other=box(other)
        return Interval(self.a+other.a,self.b+other.b)
    __radd__=__add__
    def __neg__(self):return Interval(-self.b,-self.a)
    def __sub__(self,o):return self+-box(o)
    def __rsub__(self,o):return box(o)+-self
    def __mul__(self,o):
        o=box(o); vals=[a*b for a in [self.a,self.b] for b in [o.a,o.b]]
        return Interval(min(vals),max(vals))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=box(o); assert o.a*o.b>0
        return self*Interval(1/o.b,1/o.a)
    def __rtruediv__(self,o):return box(o)/self
    def __pow__(self,p):
        assert p>=0
        ans=box(1)
        for _ in range(p):ans=ans*self
        return ans


def box(x):return x if isinstance(x,Interval) else Interval(x)
def dot(v,w):return sum(a*b for a,b in zip(v,w))
def affine(v,w,t):return [a+t*b for a,b in zip(v,w)]


def test(lam,c,h,active):
    beta=lam/(1-lam)
    l=F(1,2) if c>=0 else -F(1,2)
    def t(y):return [y,y**2-c*y**3,y**3]
    def dt(y):return [1,2*y-3*c*y**2,3*y**2]
    def exposure(s):
        v=[lam*a+(1-lam)*b for a,b in zip(t(h),t(s))]
        d=[a-b for a,b in zip(t(l),t(s))]
        p=-dot(v,d)/dot(d,d) if active else 0
        return affine(v,d,p),p
    def stationary(s):
        v,p=exposure(s)
        return dot(v,dt(s))
    width=abs(h)
    lo,hi= -beta*h-width,-beta*h+width
    assert stationary(lo)<0<stationary(hi)
    for _ in range(120):
        mid=(lo+hi)/2
        if stationary(mid)<0:lo=mid
        else:hi=mid
    assert stationary(lo)<=0<=stationary(hi)
    s=Interval(lo,hi)
    v,p=exposure(s)
    b2,b3=v[1],v[2]-c*v[1]
    if active:
        # d^T R=0 identically, stationarity hence exact cubic ~(y-l)(y-s)^2.
        assert 0<p.a<=p.b<1-lam
        assert (b3* -l).a>0
        ratio=p/abs(h)**3
    else:
        # Stationary root gives exact factor (y-s)^2 (b2+b3(y+2s)).
        for endpoint in [-F(1,2),F(1,2)]:assert (b2+b3*(endpoint+2*s)).a>0
        ratio=box(0)
    return dict(lam=str(lam),shear=str(c),h=str(h),active=active,remote_survival_coordinate=str(l) if active else None,
                stationary_root_endpoints=list(map(str,[lo,hi])),remote_mass_over_abs_h_cubed_display=float((ratio.a+ratio.b)/2),
                limiting_mass_at_exact_threshold= float(8*beta*(1+7*beta)) if (abs(c)==2 and active) else None)


if __name__=="__main__":
    cases=[]
    for lam in (F(1,3),F(1,2),F(2,3)):
        beta=lam/(1-lam)
        for sign in (1,-1):
            for hsign in (1,-1):
                for den in (1024,4096,16384):
                    h=F(hsign,den)
                    for slope in (0,1+7*beta-1,1+7*beta+1):
                        c=2*sign+slope*h
                        active=sign*(slope-1-7*beta)*h>0
                        cases.append(test(lam,c,h,active))
    Path(__file__).with_name("r2_finite_threshold_results.json").write_text(json.dumps(cases,indent=1)+"\n",encoding="utf-8")
    print(len(cases),"rational root enclosures and global supporting-polynomial checks")
    for row in cases:
        if row["lam"]=="1/2" and row["shear"]=="2" and row["active"]:
            print(row["h"],row["remote_mass_over_abs_h_cubed_display"])
