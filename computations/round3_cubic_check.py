"""Independent interval check of the active endpoint mass at critical shear.

Solve stationarity of the original squared three-channel residual. Exact rational
interval arithmetic then determines the sign of its global exposing cubic.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
import json


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __add__(self, other):
        z = box(other)
        return Interval(self.lo + z.lo, self.hi + z.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) - self

    def __mul__(self, other):
        z = box(other)
        xs = [a*b for a in (self.lo,self.hi) for b in (z.lo,z.hi)]
        return Interval(min(xs),max(xs))

    __rmul__ = __mul__

    def __truediv__(self, other):
        z = box(other)
        assert z.lo*z.hi > 0
        return self * Interval(1/z.hi,1/z.lo)

    def __pow__(self, n):
        out = box(1)
        for _ in range(n):
            out = out * self
        return out


def box(x):
    return x if isinstance(x, Interval) else Interval(Q(x),Q(x))


def check(weight, endpoint, exponent):
    h = -2*endpoint / 2**exponent
    odds = weight/(1-weight)
    scale = -odds*(1+7*odds)/endpoint**3
    x0 = (2*odds**2-scale*endpoint)/(1-weight)

    def curve(y):
        return y,y**2-y**3/endpoint,y**3

    def physical(x):
        s = h*(-odds+h**2*x)
        a, b, c = curve(h),curve(s),curve(endpoint)
        tangent = (1,2*s-3*s**2/endpoint,3*s**2)
        base = [weight*aj+(1-weight)*bj for aj,bj in zip(a,b)]
        delta = [cj-bj for cj,bj in zip(c,b)]
        p = -sum(y*d for y,d in zip(base,delta)) / sum(d*d for d in delta)
        residual = [y+p*d for y,d in zip(base,delta)]
        derivative = sum(y*t for y,t in zip(residual,tangent))
        cubic = residual[2]-residual[1]/endpoint
        return s,p,derivative,cubic

    radius = Q(1)
    for _ in range(24):
        a,b=x0-radius,x0+radius
        fa,fb=physical(a)[2],physical(b)[2]
        if fa*fb<0:
            break
        radius*=2
    else:
        raise ArithmeticError("No certified change of sign")
    for _ in range(64):
        mid=(a+b)/2
        fm=physical(mid)[2]
        if fm==0:
            a=b=mid
            break
        if fm*fa>0:
            a,fa=mid,fm
        else:
            b=mid
    s,p,_,cubic=physical(Interval(a,b))
    assert -Q(1,2)<s.lo<=s.hi<Q(1,2)
    assert h<s.lo or h>s.hi
    assert 0<p.lo<=p.hi<1-weight
    # The endpoint weight enforces equal exposing values. The root makes the
    # interior site stationary. The certificate is cubic*(y-s)^2*(y-endpoint).
    assert (endpoint*cubic).hi<0
    ratio=p/(scale*h**3)
    return dict(weight=str(weight),edge=str(endpoint),h=str(h),
                ratio_lower=str(ratio.lo),ratio_upper=str(ratio.hi))


if __name__ == "__main__":
    rows=[check(w,l,j) for w in [Q(1,9),Q(1,2),Q(8,9)] for l in [-Q(1,2),Q(1,2)] for j in (12,16,20)]
    print(json.dumps({"method":"physical raw residual, rational bisection and exact interval sign",
                      "cases":rows},indent=2))
