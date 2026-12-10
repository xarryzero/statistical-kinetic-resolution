"""Continuous primal construction and globally valid dual certificate, standard library."""
from fractions import Fraction as F
from decimal import Decimal, localcontext
import json
from math import isqrt
from pathlib import Path

L = F(1, 2)
ONE = F(1)

def feature(y):
    return (y, y*y - 4*y**3, y**3)

def tangent(y):
    return (ONE, 2*y-12*y*y, 3*y*y)

def dot(x, y):
    return sum(a*b for a, b in zip(x, y))

def primal(h, lam, s):
    # The endpoint weight minimizes the squared residual on the line with
    # support {h,s,L}. Stationarity in s is a separate scalar equation.
    ts, th, tl = (feature(y) for y in (s, h, L))
    base = [lam*a+(1-lam)*b for a, b in zip(th, ts)]
    direction = [a-b for a, b in zip(tl, ts)]
    mass = -dot(base, direction)/dot(direction, direction)
    residual = [a+mass*b for a, b in zip(base, direction)]
    slope = dot(residual, tangent(s))
    return slope, mass, dot(residual, residual)

def dual(h, lam, s):
    # Nonnegativity of (1-2y)(y-s)^2 is global on [-1/2,1/2].
    normal = (-2*s-2*s*s, 1+4*s, 2+16*s)
    deriv = (-2-4*s, F(4), F(16))
    N = lam*(1-2*h)*(h-s)**2-s*s
    dN = -2*lam*(1-2*h)*(h-s)-2*s
    S = dot(normal, normal)
    # Derivative of the normalized certificate has the same sign.
    return dN*S-N*dot(normal, deriv), max(N, F(0))**2/S

def bisect(f, left, right, count=92):
    lv, rv = f(left), f(right)
    if lv == 0:
        return left
    if rv == 0:
        return right
    if lv*rv >= 0:
        raise ValueError("Invalid stationarity bracket")
    for _ in range(count):
        mid = (left+right)/2
        value = f(mid)
        if value == 0:
            return mid
        if value*lv > 0:
            left = mid
        else:
            right = mid
    return (right+left)/2

def show_sqrt(x, digits=16):
    with localcontext() as ctx:
        ctx.prec = digits+5
        return str(+(Decimal(x.numerator)/Decimal(x.denominator)).sqrt())

def outward_sqrt(x, places=18):
    scale = 10**places
    n = isqrt((x.numerator*scale*scale)//x.denominator)
    return n, n if n*n*x.denominator == x.numerator*scale*scale else n+1

def solve(lam, h):
    B = lam/(1-lam)
    left, right = sorted((-2*B*h, F(0)))
    s = bisect(lambda u: primal(h,lam,u)[0], left,right)
    _, p, upper = primal(h,lam,s)
    # Start the dual search in a distinct symmetric interval.
    rad = 3*B*abs(h)
    t = bisect(lambda u: dual(h,lam,u)[0], -rad,rad)
    _, low = dual(h,lam,t)
    assert -L < s < L and min(lam,p,1-lam-p) > 0
    assert low <= upper and (upper-low)/(B*h*h)**2 < F(1,10**44)
    scale2 = (B*h*h)**2
    low_units = outward_sqrt(low/scale2)[0]
    high_units = outward_sqrt(upper/scale2)[1]
    return {"lambda":str(lam), "h":str(h), "scaled_distance_times_1e18": [low_units, high_units],
            "endpoint_weight_over_Bh2": format(float(p/(B*h*h)), ".12g"),
            "s_over_h":format(float(s/h), ".12g"),
            "primal_companion_node":str(s), "primal_endpoint_mass":str(p),
            "dual_double_contact_node":str(t)}

def main():
    rows = [solve(lam,sgn*F(1,den)) for lam in (F(1,5),F(1,2),F(4,5))
            for sgn in (-1,1) for den in (256,1024,8192,65536)]
    data = {"axes":"centered survival y=e^(-k)-1/2", "type":"synthetic, exact rational brackets",
            "distance_scale":"D/[lambda/(1-lambda)*h^2]",
            "asymptotic_value":"1/sqrt(5)", "rows":rows}
    dest = Path(__file__).with_name("correlated_cubic_results.json")
    dest.write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
    print(f"{len(rows)} rational brackets verified; largest width in units of 1e-18:",
          max(r['scaled_distance_times_1e18'][1]-r['scaled_distance_times_1e18'][0] for r in rows))
    for r in rows:
        if r["lambda"]=="1/2":
            print(r["h"],r["scaled_distance_times_1e18"],r["endpoint_weight_over_Bh2"])

if __name__=="__main__":
    main()

