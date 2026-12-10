"""Two rational finite-band edge cases from an independent reading of Theorem 7.

Times (1,3), widths (0,1); infinity is the compactifying rate, and rate zero is finite.
Only the Python 3 standard library is required.
"""
from fractions import Fraction as F
import json


def d(x):
    return (1+x)*(1+3*x)


def moments(reference, eta):
    return [reference**j / d(reference) + F(3,2)*eta*(-F(1,3))**j for j in range(3)]


def test_zero_companion():
    x, z, eta = F(1), F(2), F(3,28)
    m0, m1, m2 = moments(x, eta)
    assert [m0, m1, m2] == [F(2,7), F(1,14), F(1,7)]
    assert m0*m2-m1*m1 == F(1,28)
    # Q(k)=k/2 normalized at the prescribed z=2.  E[Q k^j]=E[Q^2] z^j.
    assert m1/2 == m2/4 and m2/2 == z*m2/4
    assert m2*d(z)/4 == F(3,4)
    signal = lambda t: F(3,4)/(1+t*z) + F(1,4)
    assert signal(1) == F(1,2) and signal(3) == F(5,14) == F(1,4)+eta
    # The polynomial numerator coefficients of
    # D(z)Q(k)^2/D(k) = 7/4 - (21/8)F1(k) + (7/8)F2(k).
    a0,a1,a2 = F(7,4),-F(21,8),F(7,8)
    assert [a0+a1+a2, 4*a0+3*a1+a2, 3*a0] == [0,0,F(21,4)]
    assert a0+a1*signal(1)+a2*signal(3) == F(3,4)
    assert m1-(m2/4)*z == 0             # H1
    assert m0-m2/4 == F(1,4)            # H0
    return {"physical_query_mass":"3/4", "companion_rate":"0", "H0":"1/4", "H1":"0",
            "penalty_at_infinity":"7/4"}


def test_constant_reproducer():
    x, z, eta = F(3), F(1), F(1,40)
    m0,m1,m2 = moments(x,eta)
    assert [m0,m1,m2] == [F(1,16),F(1,16),F(11,48)]
    assert m0*m2-m1*m1 == F(1,96)
    assert 16*m0 == 16*m1 == 1         # G (16,0)^T = (1,1)^T
    assert d(z)*m0 == F(1,2)
    assert F(1,2)/(1+z) == F(1,4) and F(1,2)/(1+3*z) == F(1,8)
    # The numerator of 8/D(k) = -4 F1(k) + 12 F2(k) is the constant 8.
    assert -4+12 == 8 and -4*3+12 == 0
    assert -4*F(1,4)+12*F(1,8) == F(1,2)
    for rate in [F(3), F(5), F(97), F(2**32)]:
        weight=(rate-3)/(2*(rate-1))
        f1=weight/2+(1-weight)/(1+rate)
        f2=weight/4+(1-weight)/(1+3*rate)
        assert f1 == F(1,4) and f2 == (3*rate-1)/(8*(1+3*rate))
        assert f2-F(3,40) == (3*rate-4)/(20*(1+3*rate)) > 0
        assert F(1,8)-f2 == 1/(4*(1+3*rate)) > 0
        assert F(1,2)-weight == 1/(rate-1) > 0
    return {"compact_query_mass":"1/2", "companion_rate":"infinity", "Gram_determinant":"1/96",
            "reproducer_degree":0, "penalty_at_infinity":"0", "physical_supremum_attained":False}


if __name__ == "__main__":
    print(json.dumps([test_zero_companion(), test_constant_reproducer()],indent=2))

