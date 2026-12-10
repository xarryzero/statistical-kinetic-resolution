"""Finite rational stress tests for the moment completion in Lemma A. Python 3, standard library."""
import csv
from fractions import Fraction as F
from math import prod
from pathlib import Path
import sys


def solve_positive(matrix, rhs):
    """LDL elimination on an exactly symmetric matrix; positive pivots certify definiteness."""
    a = [list(row) + [v] for row, v in zip(matrix, rhs)]
    n = len(a)
    for j in range(n):
        assert a[j][j] > 0
        for i in range(j + 1, n):
            ratio = a[i][j] / a[j][j]
            for k in range(j, n + 1):
                a[i][k] -= ratio * a[j][k]
    u = [F(0)] * n
    for j in reversed(range(n)):
        u[j] = (a[j][n] - sum(a[j][k] * u[k] for k in range(j + 1, n))) / a[j][j]
    return u


def run(r, H, lam, shifted, tiny):
    x = ([F(0), H, H**3, H**6, H**10])[:r]
    raw = [F(1)] + [H**(2*i+1) for i in range(1, r)]
    gap = H**(2*r+4)
    if tiny:
        # H=1/64 here. The last weight and gap are far below every input in the base grid.
        raw[-1] = F(1, 2**320)
        gap = F(1, 2**512)
    w = [wi / sum(raw) for wi in raw]
    z = H if r == 1 else x[-1] - gap
    degree = 2*r
    ell = [prod((z-xj)/(xi-xj) for j,xj in enumerate(x) if i != j) for i,xi in enumerate(x)]
    omega = 1 / sum(li*li/wi for li,wi in zip(ell,w))
    d2 = prod(z-xi for xi in x)**2 * omega
    beta = lam / (1-lam)
    delta = beta*d2
    tau = delta/4 if shifted else F(0)
    a = lam*omega/(1-tau)
    moments = [sum(wi*xi**j for wi,xi in zip(w,x)) for j in range(degree+1)]
    target = [m + (delta*F((-1)**j,j+1) if shifted and j else 0)
              for j,m in enumerate(moments[:-1])]
    residual = [m-a*z**j for j,m in enumerate(target)]
    g = [[residual[i+j] for j in range(r)] for i in range(r)]
    h = residual[r:2*r]
    v = solve_positive(g,h)
    top = sum(ai*bi for ai,bi in zip(v,h))
    uM = (top + a*z**degree - moments[-1])/delta
    assert top == sum(v[i]*v[j]*g[i][j] for i in range(r) for j in range(r))
    def Q(s):
        return s**r - sum(vj*s**j for j,vj in enumerate(v))
    assert Q(z) != 0
    if not shifted:
        assert uM == 1
        assert a*Q(z)**2-sum(wi*Q(xi)**2 for wi,xi in zip(w,x)) == delta
    # The residual localizers below are congruent to diag(q_i(8H +/- y_i)).
    # The r-point spectral representation follows analytically from the flat Schur complement.
    for sign in (-1, 1):
        local = [[8*H*g[i][j] + sign*residual[i+j+1] for j in range(r)] for i in range(r)]
        solve_positive(local, [F(0)]*r)
    err = abs(uM-1)/H
    return [r,str(H),str(lam),int(shifted),int(tiny),str(8),str(err.numerator),str(err.denominator)]


def main(destination):
    rows = [run(r,H,lam,shifted,False)
            for r in (1,2,3,4,5) for H in (F(1,32),F(1,128))
            for lam in (F(1,7),F(5,6)) for shifted in (False,True)]
    rows.extend(run(3,F(1,64),lam,shifted,True)
                for lam in (F(1,7),F(5,6)) for shifted in (False,True))
    with Path(destination).open("w",encoding="utf-8",newline="") as stream:
        w=csv.writer(stream)
        w.writerow(["r","H","lambda","shifted","extra_weak","support_radius_over_H",
                    "abs_uM_minus_one_over_H_numerator","abs_uM_minus_one_over_H_denominator"])
        w.writerows(rows)
    print(f"{len(rows)} rational cases passed, max normalized shift error = "
          f"{max(float(F(int(a[-2]),int(a[-1]))) for a in rows):.9g}")


if __name__ == "__main__":
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    main(sys.argv[1] if len(sys.argv)>1 else "Collision-Moment-Stress.csv")
