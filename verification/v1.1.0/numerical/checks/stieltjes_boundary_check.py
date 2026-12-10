"""Exact stress test for the alternating corner. Python 3 standard library."""
from fractions import Fraction as F
import json
from pathlib import Path


def check(eta):
    z = F(2)
    # Reference delta_1. D(1)=6, the two active poles have weights eta, 2*eta.
    moment = [F(1, 6) + eta * ((-1) ** j + 2 * F(-1, 2) ** j) for j in range(3)]
    s0, s1, s2 = moment
    det = s0 * s2 - s1 * s1
    assert det > 0 and s0 > 0
    y = (s2 - z * s1) / (s1 - z * s0)
    qz = (s1 - y * s0) / (z - y)
    qy = s0 - qz
    assert qz > 0 and qy > 0 and qz == det / (s2 - 2*z*s1 + z*z*s0)
    assert all(qy*y**j+qz*z**j == m for j,m in enumerate(moment))
    den = lambda x: (1+x)*(1+2*x)
    assert qy * den(y) + qz * den(z) == 1
    readings = [F(1,2)-eta,F(1,3)+eta]
    assert all(qy*den(y)/(1+j*y)+qz*den(z)/(1+j*z) == m
               for j,m in enumerate(readings,1))
    assert (s1-qz*z >= 0) == (y>=0)
    assert (s1-qz*z >= s0-qz) == (y>=1)
    return {'eta':str(eta),'det':str(det),'companion':str(y),'query_mass_candidate':str(qz*den(z)),
            'corner':[str(m) for m in readings], 'positive_companion':y>0, 'companion_in_[1,2]':1<=y<=2}


if __name__ == '__main__':
    rows = [check(F(1,100)),check(F(1,10))]
    assert rows[0]['positive_companion'] and not rows[0]['companion_in_[1,2]']
    assert not rows[1]['positive_companion']
    print(json.dumps(rows,indent=2))
