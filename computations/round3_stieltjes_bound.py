"""Exact rational replay of the pole-measure bound in Theorem 7."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
import json


def solve(rows, rhs):
    a = [row[:] + [v] for row, v in zip(rows, rhs)]
    n = len(a)
    for k in range(n):
        pivot = next(i for i in range(k, n) if a[i][k])
        a[k], a[pivot] = a[pivot], a[k]
        a[k] = [t / a[k][k] for t in a[k]]
        for i in range(n):
            if i != k:
                s = a[i][k]
                a[i] = [aa - s * bb for aa, bb in zip(a[i], a[k])]
    return [row[-1] for row in a]


def evaluate(r, n, mode, active, xi):
    tau = [Q(1+j*j+2*j, 4+r) for j in range(2*r)]
    p = [-1/u for u in tau]
    z = Q(1)
    x = [z+(-1)**i*Q(i+1,n**(i+1 if mode == "nested" else 1)) for i in range(r)]
    raw = [Q(1+(i%2),n**(i%2 if mode == "vanishing" else 0)) for i in range(r)]
    w = [v/sum(raw) for v in raw]
    sigma = [(ii%3)+1 if active == "all" or ii == 2*r-1 else 0 for ii in range(2*r)]
    D = lambda y: prod(1+t*y for t in tau)
    P = lambda y: prod(y-xx for xx in x)
    tilts = [v/D(xx) for v, xx in zip(w, x)]
    slope = [prod(u-v for j, v in enumerate(x) if i != j) for i,u in enumerate(x)]
    omega = 1/sum((P(z)/((z-u)*s))**2/ww for ww,u,s in zip(tilts,x,slope))
    d2 = P(z)**2*omega
    pi = [d2/(ww*(z-u)**2*s**2) for ww,u,s in zip(tilts,x,slope)]
    assert sum(pi) == 1
    eps2 = max((z-u)**2*v for u,v in zip(x,pi))
    poles = [Q(sig)/abs(prod(1-v/u for v in tau if v != u)) for sig,u in zip(sigma,tau)]
    C = sum(a*P(y)**2 for a,y in zip(poles,p))
    Ci = [-sum(a*P(y)**2/(y-xx) for a,y in zip(poles,p)) for xx in x]
    eta = xi*d2/C
    def G(k):
        return sum(ww*xx**k for ww,xx in zip(tilts,x))+eta*sum(a*y**k for a,y in zip(poles,p))
    matrix = [[G(i+j) for j in range(r+1)] for i in range(r+1)]
    vz = [z**i for i in range(r+1)]
    q = solve(matrix, vz)
    K = sum(aa*bb for aa,bb in zip(q, vz))
    A = D(z)/K
    f = xi/(1+xi)
    corr = sum(v*(z-xx)*c/C for v,xx,c in zip(pi,x,Ci))
    signed = f-2*f**2*corr
    val = A/(D(z)*omega)
    radius2 = sum(a*P(y)**2/C*sum(v*(z-xx)**2/(y-xx)**2 for v,xx in zip(pi,x)) for a,y in zip(poles,p))
    margin = min(x)
    upper = f**2*max(1,xi)*r*eps2/margin**2
    assert -f**2*radius2 <= val-signed <= xi*f**2*radius2
    assert radius2 <= r*eps2/margin**2 and abs(val-signed)<=upper
    support = (2*f**2*(2+xi)*r*eps2/margin**2 < ((1-f)/2)**2 and
               r*r*eps2*xi < margin**2*((1-f)/2)**2)
    return dict(normalized=float(val),signed=float(signed),error=float(abs(val-signed)),
                certified_bound=float(upper),utilization=float(abs(val-signed)/upper),
                physical_sufficient=bool(support),order=r,separation_denominator=n,
                spacing_and_weights=mode,active=active,xi=str(xi))


if __name__ == "__main__":
    rows = [evaluate(*case) for case in product((1,2,3,4),(8,32,256),("regular","nested","vanishing"),
                                               ("all","one"),(Q(1,4),Q(1),Q(4)))]
    result = {"arithmetic":"All assertions use exact rational arithmetic; displayed diagnostics are rounded.",
              "cases":len(rows),"physical_sufficient":sum(t["physical_sufficient"] for t in rows),
              "largest_certified_fraction":max(rows,key=lambda t:t["utilization"]),
              "largest_absolute_error":max(rows,key=lambda t:t["error"])}
    print(json.dumps(result,indent=2))
