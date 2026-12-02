"""Independent exact-arithmetic checks for the rational channel extension.
Run from any working directory with Python >=3.9 and SymPy.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import math

import sympy as sp

x = sp.Symbol("x")
R = sp.Rational


def polynomial(expr):
    return sp.Poly(expr, x, domain=sp.QQ)


def audit_corner(sites, weights, z, times, widths):
    """Build two certificates independently: Gram/quadrature and raw residues."""
    r = len(sites)
    assert len(times) == 2*r and sum(weights) == 1
    D = polynomial(sp.prod(1+t*x for t in times))
    P = polynomial(sp.prod(x-a for a in sites))
    v = sp.Matrix([z**j for j in range(r+1)])
    Rpol = [P.exquo(polynomial(x-a)) for a in sites]
    slopes = [ri.eval(a) for ri, a in zip(Rpol, sites)]
    tilted = [w/D.eval(a) for w, a in zip(weights, sites)]
    ell = [ri.eval(z)/slope for ri, slope in zip(Rpol, slopes)]
    omega = 1/sum(l*l/w for l, w in zip(ell, tilted))
    d2 = P.eval(z)**2 * omega
    pi = [omega*l*l/w for l, w in zip(ell, tilted)]
    eps2 = max((z-a)**2 * p for a, p in zip(sites, pi))
    poles = [-1/t for t in times]
    residues = [sp.prod(1-s/t for s in times if s != t) for t in times]

    def pole_sum(poly):
        return sum(sigma*poly.eval(p)/abs(den)
                   for sigma, p, den in zip(widths, poles, residues))

    def base(poly):
        return sum(w*poly.eval(a) for w, a in zip(tilted, sites))

    C = pole_sum(P**2)
    eta = d2/C
    def integral(poly):
        return base(poly)+eta*pole_sum(poly)

    moments = [integral(polynomial(x**j)) for j in range(2*r+1)]
    G = sp.Matrix(r+1, r+1, lambda i, j: moments[i+j])
    assert all(G[:k,:k].det()>0 for k in range(1,r+2))
    coeff = G.inv()*v
    Q = polynomial(sum(coeff[j]*x**j for j in range(r+1))).monic()
    assert Q.eval(z) != 0 and Q.gcd(Q.diff()).degree() == 0
    assert Q.count_roots(R(0), R(4)) == r and Q.eval(0)*Q.eval(4) != 0
    U = polynomial(x-z)*Q
    assert all(integral(U*polynomial(x**j)) == 0 for j in range(r))
    A = D.eval(z)/(v.dot(coeff))
    assert 0 < A < 1 and integral(D) == 1
    H1 = sp.Matrix(r, r, lambda i,j: moments[i+j+1]-(A/D.eval(z))*z**(i+j+1))
    assert all(H1[:k,:k].det()>0 for k in range(1,r+1))
    # Independent raw majorant, evaluated on the maximizing signs.
    N = (Q**2).mul_ground(D.eval(z)/Q.eval(z)**2)
    alpha = N.LC()/D.LC()
    c = [N.eval(p)/den for p, den in zip(poles, residues)]
    raw = [sum(w/(1+t*a) for w, a in zip(weights, sites)) for t in times]
    dual = alpha+sum(cj*y+abs(cj)*eta*s for cj,y,s in zip(c,raw,widths))
    assert dual == A
    for j, t in enumerate(times):
        assert sp.sign(c[j]) == (-1)**(j+1)
        actual = integral(D.exquo(polynomial(1+t*x)))
        assert actual == raw[j]+(-1)**(j+1)*widths[j]*eta
    asym0 = R(1,2)
    asym1 = asym0-2*asym0**2*sum(p*(z-a)*(-pole_sum(ri*P))/C
                                  for p,a,ri in zip(pi,sites,Rpol))
    normalized = A/(D.eval(z)*omega)
    return {"r":r,"z":str(z),"nodes":list(map(str,sites)),
            "epsilon":float(sp.sqrt(eps2)), "exact_max_mass":str(A),
            "normalized_mass":float(normalized),
            "leading_error":float(normalized-asym0),
            "signed_error":float(normalized-asym1),
            "signed_error_per_epsilon2":float((normalized-asym1)/eps2),
            "positive_companion_root_count":r,
            "exact_atom_dual_gap":"0"}


def wedge_test():
    # Local top (1,1), endpoint ray (1,-2), positive cone parametrized by y.
    p = F(1,5)
    rem = [1+p,1-2*p]
    assert rem[0]-2*rem[1] == 0 and rem[1]>0
    return {"gamma_local_squared":"2","gamma_global_squared":str(sum(k*k for k in rem)),
            "replication_factor":str(F(2)/sum(k*k for k in rem))}


def cauchy_statistics():
    # Primal two-site construction and a global degree-two dual.
    t = (F(1), F(3))
    slope = [-ti/(1+ti)**2 for ti in t]
    top = [ti**2/(1+ti)**3 for ti in t]
    dot = lambda a,b:sum(ai*bi for ai,bi in zip(a,b))
    correction = -2*dot(slope,top)/dot(slope,slope)
    gamma2 = dot(top,top)-dot(slope,top)**2/dot(slope,slope)
    f = lambda ti,k:1/(1+ti*k)
    den = lambda k:(1+t[0]*k)*(1+t[1]*k)
    rows = []
    for N in (16,64,256,1024):
        h = F(1,N)
        z,s = 1+h, 1-h+correction*h*h
        diff = [(f(ti,z)+f(ti,s))/2-f(ti,F(1)) for ti in t]
        upper2 = dot(diff,diff)
        b = [(-1/ti-s)**2/(1-t[1-j]/ti) for j,ti in enumerate(t)]
        margin = (z-s)**2/(2*den(z))-(1-s)**2/den(F(1))
        assert margin>0
        lower2 = margin**2 / dot(b,b)
        assert 0<lower2<=upper2
        rows.append({"h":str(h),
                     "lower_squared_over_h4":str(lower2/h**4),
                     "upper_squared_over_h4":str(upper2/h**4),
                     "lower_over_limit":math.sqrt(lower2/(h**4*gamma2)),
                     "upper_over_limit":math.sqrt(upper2/(h**4*gamma2))})
    return {"gamma_squared":str(gamma2),"enclosures":rows}


def cauchy_aperture():
    # Endpoint compactification and zero jet included exactly; order >2 also tested.
    t = [R(a) for a in (1,2,4,7,11,16)]
    rows = {}
    offsets = [R(-1),R(-1,2),R(0),R(3,4),sp.oo]
    for M in (2,4):
        n = len(t)
        a0 = sp.Matrix([1/(1+ti) for ti in t])
        jet = lambda j:sp.Matrix([s*(-ti/(1+ti))**j for s,ti in zip(a0,t)])
        L = sp.Matrix.hstack(*(jet(j) for j in range(1,M)))
        proj = sp.eye(n)-L*(L.T*L).inv()*L.T
        rays = []
        for d in offsets:
            if d==0:
                a = jet(M)
            elif d==sp.oo:
                a = -a0
            else:
                a = (sp.Matrix([1/(1+ti*(1+d)) for ti in t])-a0)*(1+d**M)/d**M
            rays.append(proj*a)
        A = sp.Matrix.hstack(*rays)
        G = A.T*A
        counts = {}
        for order in range(1,min(len(offsets),n-M+1)+1):
            I = list(combinations(range(len(offsets)),order))
            assert all(G.extract(i,j).det()>0 for i in I for j in I)
            counts[str(order)] = len(I)**2
        cos2 = [G[2,i]**2/(G[2,2]*G[i,i]) for i in range(5)]
        assert cos2[0]<cos2[1]<cos2[2]>cos2[3]>cos2[4]
        rows[str(M)] = {"positive_ordered_minors":counts,
                        "worst_endpoint_cosine":float(sp.sqrt(min(cos2)))}
    return rows


def main():
    cases = []
    for H in (R(1,12),R(1,48),R(1,192)):
        cases.append(audit_corner([R(1)],[R(1)],1+H,[R(1),R(3)],[1,2]))
        cases.append(audit_corner([R(1),R(3)],[1-H**2,H**2],3+H,
                                  list(map(R,[1,2,4,7])),[1,0,2,1]))
        cases.append(audit_corner([R(1),1+H**2,R(3)],
                                  [H**2,1-H**2-H**4,H**4],1+H**3,
                                  list(map(R,[1,2,4,7,11,16])),[0,2,1,3,1,0]))
    payload = {"method":"SymPy QQ exact dual, raw readings, positive definite Gram, Sturm root count, Gaussian quadrature orthogonality; decimals for normalized summaries",
               "finite_tolerance_cases":cases,"ordinary_ect":wedge_test(),
               "cauchy_statistical_bounds":cauchy_statistics(),
               "cauchy_ordered_minors":cauchy_aperture()}
    out = Path(__file__).with_name("r2_kernel_results.json")
    out.write_text(json.dumps(payload, indent=2)+"\n",encoding="utf-8")
    print("9 finite-tolerance rational certificates and all projected kernel minors passed.")
    for row in cases:
        print(row["r"], f'eps={row["epsilon"]:.4g}, signed error / eps^2={row["signed_error_per_epsilon2"]:.5g}')


if __name__ == "__main__":
    main()