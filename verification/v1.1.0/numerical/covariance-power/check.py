"""Check the new figure and three theorem interfaces using independent calculations."""
import json
from itertools import combinations
from pathlib import Path

import numpy as np
from sympy import Matrix, Rational as Q, eye, zeros

from render import aperture, cosine, design_vectors, FAMILIES, inflation, power

OUT = Path(__file__).resolve().parent


def check_bisectors():
    comparisons = 0
    for b in FAMILIES:
        jet, left, right = design_vectors(b)
        a = jet / np.linalg.norm(jet)
        contact = min([left, right], key=lambda v: cosine(a, v))
        unit = contact / np.linalg.norm(contact)
        difference = a - unit
        for k in [1., 3., 7., 20., 100.]:
            g = np.eye(3) + (k-1) * np.outer(difference, difference) / (difference @ difference)
            tau = max(0., -jet @ g @ unit / (unit @ g @ unit))
            residual = jet + tau * unit
            direct_ratio = jet @ g @ jet / (residual @ g @ residual)
            assert abs(direct_ratio - inflation(k, aperture(b))) < 2e-11
            comparisons += 1
        mean = 2 - 2/b + 1/b**2
        reciprocal_correlation = (mean**2 - 1) / (b + 1 - 2/b + 1/b**3 - mean**2)
        assert abs(cosine(a, right) - reciprocal_correlation) < 2e-13
    assert abs(power(1., 5.) - .29706238745) < 1e-10
    assert abs(power(5., 5.) - .8) < 1e-14
    return comparisons


def check_minors(m, times):
    # At k*=log(2), choosing z=exp(-x) rational makes every raw column rational.
    # Index order corresponds to increasing displacement. Positive h factors, Taylor
    # factorials and the column's norm may be dropped without changing any minor sign.
    points = [Q(2), Q(7, 4), 1+Q(1, 2**18), Q(1), 1-Q(1, 2**21), Q(1, 4), Q(0)]
    weights = [Q(i+1, 3*i+1) for i in range(len(times))]
    def jet(j):
        return Matrix([w * 2**(-Q(t)) * (-t)**j for t, w in zip(times, weights)])

    lower = Matrix.hstack(*[jet(j) for j in range(1, m)])
    proj = eye(len(times)) - lower * (lower.T * lower).inv() * lower.T
    columns = [jet(m) if z == 1 else Matrix(
        [w * 2**(-Q(t)) * (z**t - 1) for t, w in zip(times, weights)]) for z in points]
    mat = Matrix.hstack(*columns)
    gram = mat.T * proj * mat
    ranks = []
    for order in range(1, len(times) - m + 2):
        indices = list(combinations(range(len(points)), order))
        for rows in indices:
            for cols in indices:
                assert gram.extract(rows, cols).det() > 0, (times, rows, cols)
        ranks.append(len(indices)**2)
    assert gram.rank() == len(times) - m + 1
    return ranks


def check_joint_limit():
    b1 = Matrix([1,0,0])
    b2 = Matrix([-1,1,0])
    b3 = Matrix([Q(3,4),-Q(3,2),1])
    c0 = Matrix([[1,Q(7,8),Q(17,32)], [Q(7,8),1,Q(7,8)],[Q(17,32),Q(7,8),1]])
    g = b2-4*b3
    assert c0*g == zeros(3,1)
    assert 16*c0*(b2-2*b3) == Matrix([-1,1,Q(11,4)])
    rows = []
    for lam in [Q(1,4), Q(1,2), Q(3,4)]:
        beta = lam/(1-lam)
        for exponent in [7,11,17,23]:
            for sign in [-1,1]:
                h = sign * Q(1,2**exponent)
                delta = beta*h**2
                upper_contact = -beta*h - 3*delta/(1-lam)
                poly = lambda y: y**2*(1-4*y)
                p = (lam*poly(h)+(1-lam)*poly(upper_contact))/(poly(upper_contact)+Q(1,4))
                assert 0 < p < 1-lam and -Q(1,2) < upper_contact < Q(1,2)
                m1,m2,m3 = [lam*h**i+p*Q(1,2)**i+(1-lam-p)*upper_contact**i for i in [1,2,3]]
                raw = Matrix([m1,m1+m2,3*m1/4+3*m2/2+m3])
                assert raw.dot(g) == 0
                s = -beta*h
                normal = (-2*s-2*s**2)*b1 + (1+4*s)*b2-2*b3
                numerator = lam*(1-2*h)*(h-s)**2-s**2
                assert numerator > 0
                for path, epsilon in [('slow',Q(1,2**(exponent//2))),('equal',abs(h)),
                                      ('eighth',h**8),('superalgebraic',Q(1,2**(exponent**2)))]:
                    cov = (1-epsilon)*c0+epsilon*eye(3)
                    lower_sq = numerator**2 / normal.dot(cov*normal) / (4*delta)**2
                    upper_sq = raw.dot(cov.inv()*raw)/(4*delta)**2
                    assert 0 < lower_sq <= upper_sq
                    rows.append({"lambda": str(lam), "h": str(h), "path": path,
                                 "lower_squared_ratio": str(lower_sq),
                                 "upper_squared_ratio": str(upper_sq)})
    return rows


def main():
    figure_checks = check_bisectors()
    cases = [{"M": m, "times": t, "positive_ordered_minors_by_order": check_minors(m, t)}
             for m,t in [(2,[1,3,7,9]),(4,[1,2,4,5,8,11]),(4,[1,3,6,8])]]
    joint = check_joint_limit()
    report = {"metric_attainment_checks": figure_checks,
              "mixed_minors": cases, "number_joint_brackets": len(joint), "joint_brackets": joint}
    (OUT / "covariance-checks.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(f"Metric checks {figure_checks}; ordered positive minors "
          f"{sum(sum(x['positive_ordered_minors_by_order']) for x in cases)}; "
          f"exact one-sided lower/upper pairs {len(joint)}.")


if __name__ == "__main__":
    main()

