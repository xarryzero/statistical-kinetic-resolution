"""Rational audit for prescribed active faces on consecutive and irregular grids."""
from fractions import Fraction as F
from itertools import product
from math import factorial, comb, prod
from pathlib import Path
import json

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def linear_solve(A,b):
    out=[list(row)+[v] for row,v in zip(A,b)]
    n=len(out)
    for j in range(n):
        k=next(i for i in range(j,n) if out[i][j])
        out[j],out[k]=out[k],out[j]
        out[j]=[v/out[j][j] for v in out[j]]
        for i in range(n):
            if i!=j:
                f=out[i][j]
                out[i]=[a-f*z for a,z in zip(out[i],out[j])]
    return [row[-1] for row in out]

def check(times,M,inside,ends):
    # Raw f_j=X^t_j. Zero and infinity in rate correspond to X=1 and 0.
    c=F(1,2)
    x0=[c**t for t in times]
    jets=[[v*F((-t)**j,factorial(j)) for v,t in zip(x0,times)] for j in range(1,M+1)]
    def diff(x): return [x**t-v for v,t in zip(x0,times)]
    con=jets.copy()
    rhs=[F(0)]*(M-1)+[F(1)]
    for x in inside:
        con.extend([diff(x),[t*x**(t-1) for t in times]])
        rhs.extend([F(0),F(0)])
    con.extend(diff(x) for x in ends);rhs.extend([F(0)]*len(ends))
    b=linear_solve(con,rhs)
    g=[F(0)]*(max(times)+1)
    g[0]=-dot(b,x0)
    for t,v in zip(times,b): g[t]=v
    q=g.copy()
    for x in [c]*M+[x for x in inside for _ in range(2)]+list(ends):
        out=[F(0)]*(len(q)-1)
        for i in range(len(q)-1,0,-1): out[i-1]=q[i]+(x*out[i] if i<len(out) else 0)
        assert q[0]+x*out[0]==0
        q=out
    # Factors for a contact at X=1 have negative orientation on (0,1).
    q=[v*(-1 if 1 in ends else 1) for v in q]
    deg=len(q)-1
    bern=[sum(q[i]*F(comb(j,i),comb(deg,i)) for i in range(j+1)) for j in range(deg+1)]
    assert min(bern)>0                 # global continuous certificate
    sites=list(inside)+list(ends)
    weights=[F(j+1,7) for j in range(len(sites))]
    R=[v+sum(p*diff(x)[j] for p,x in zip(weights,sites)) for j,v in enumerate(jets[-1])]
    assert dot(R,b)==1
    n=len(times)
    W=[[b[i]*b[j]+int(i==j)-R[i]*R[j]/dot(R,R) for j in range(n)] for i in range(n)]
    assert [dot(row,R) for row in W]==b
    cols=jets[:-1]+[diff(x) for x in sites]
    gram=[[dot(v,z) for z in cols] for v in cols]
    linear_solve(gram,[F(1)]*len(cols)) # full-column-rank proof
    def inner(x,y): return dot(x,[dot(row,y) for row in W])
    lo=jets[:-1]
    coeff=linear_solve([[inner(x,y) for y in lo] for x in lo],[inner(x,jets[-1]) for x in lo])
    jet=[v-sum(a*y[j] for a,y in zip(coeff,lo)) for j,v in enumerate(jets[-1])]
    loc2=inner(jet,jet)
    assert loc2>1
    return dict(times=times,M=M,interior=list(map(str,inside)),endpoints=list(map(str,ends)),
                remote_masses_per_delta=list(map(str,weights)),raw_normal=list(map(str,b)),
                precision=[list(map(str,row)) for row in W],positive_bernstein=list(map(str,bern)),
                global_squared="1",jet_only_squared=str(loc2))

if __name__=="__main__":
    cases=[([1,2,3,4],2,[F(1,3)],[]),([1,3,4,7],2,[F(1,3)],[]),
           ([1,3,4,5,8,9],4,[F(3,4)],[]),([1,3,5,6,8,9],2,[F(2,3)],[F(0),F(1)]),
           ([1,2,3,4,5,6],2,[F(1,4),F(3,4)],[])]
    rows=[check(*case) for case in cases]
    Path(__file__).with_name("contact_realization_results.json").write_text(json.dumps(rows,indent=2)+"\n",encoding="utf-8")
    print("Five global polynomial quotients, prescribed remote supports and exact SPD identities verified.")

