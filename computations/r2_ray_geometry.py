"""Exact rational tests of projected kernel total positivity, angular aperture and the phase boundary."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, sqrt
from pathlib import Path
import json


def det(a):
    a=[list(row) for row in a]; ans=F(1)
    for j,row in enumerate(a):
        k=next((k for k in range(j,len(a)) if a[k][j]),None)
        if k is None:return F(0)
        if k!=j:
            a[j],a[k]=a[k],a[j]
            ans=-ans
        pivot=a[j][j]
        ans*=pivot
        for i in range(j+1,len(a)):
            f=a[i][j]/pivot
            for k in range(j+1,len(a)):
                a[i][k]-=f*a[j][k]
    return ans


def kernel(times,r,x,weights,sites):
    M=2*r
    # Change of coordinate to X=exp(-k), where X=x is the centre, and a positive scaling.
    # The lower jets transform triangularly; the projected even top jet changes by a positive scalar.
    jets=[[F(comb(t,j))*x**(t-j) if t>=j else F(0) for t in times] for j in range(1,M+1)]
    def h(s):
        return [v/(s-x)**M for t in times for v in [s**t-x**t]] if s!=x else jets[-1]
    def dot(v,w):return sum(p*a*b for p,a,b in zip(weights,v,w))
    def gram(a,b): return [[dot(v,w) for w in b] for v in a]
    b=jets[:-1]; d=det(gram(b,b))
    assert d>0
    return [[det(gram(b+[h(s)],b+[h(t)]))/d for t in sites] for s in sites]


def test(times,r,x,weights):
    sites=sorted({F(0),F(1,6),F(1,3),x,F(1,2),F(3,4),F(1)})
    k=kernel(times,r,x,weights,sites)
    i=sites.index(x); n=len(sites); lower=[]; ct=0
    dim=len(times)-2*r+1
    for p in range(1,min(3,dim)+1):
        ids=list(combinations(range(n),p))
        candidates=[det([[k[a][b] for b in cols] for a in rows]) for rows in ids for cols in ids]
        assert min(candidates)>0
        lower.append(str(min(candidates)));ct+=len(candidates)
    cs=[k[i][j]**2/(k[i][i]*k[j][j]) for j in range(n)]
    if dim==1:
        assert all(c==1 for c in cs)
    else:
        assert all(a<b for a,b in zip(cs[:i],cs[1:i+1]))
        assert all(a>b for a,b in zip(cs[i:],cs[i+1:]))
    return dict(times=times,r=r,x=str(x),precisions=list(map(str,weights)),sites=list(map(str,sites)),
                minors_checked=ct,smallest_minor_by_order=lower,
                sorted_cosine_squared=list(map(str,cs)),endpoint_cosine_squared=str(min(cs)))


def main():
    cases=[([1,2],1,F(1,2),[1,1]),([1,2,3],1,F(1,2),[1,1,1]),
           ([1,3,5,7],1,F(1,3),[3,1,5,7]),([1,2,3,4],2,F(2,5),[2,4,3,1]),
           ([1,2,3,5,8,9],2,F(2,5),[2,4,3,1,7,5]),
           ([1,2,3,4,5,6,8,12],3,F(1,2),[2,4,3,1,7,5,9,1])]
    rows=[test(t,r,x,list(map(F,w))) for t,r,x,w in cases]
    # Look for strict effects of one additional equal-variance channel using exact endpoint expressions.
    results=[]
    for x in (F(1,4),F(1,2),F(3,4)):
        def cosine(ts):
            k=kernel(ts,1,x,[F(1)]*len(ts),[F(0),x,F(1)])
            return min(k[0][1]**2/(k[0][0]*k[1][1]),k[2][1]**2/(k[2][2]*k[1][1]))
        up=False;down=False
        for t in combinations(range(1,9),3):
            a=cosine(t)
            for new in (1,2,3,4,5,6,7,8,9):
                if new in t: continue
                b=cosine(sorted((*t,new)))
                if b>a and not up or b<a and not down:
                    results.append(dict(centre=str(x),times=t,added_time=new,before=str(a),after=str(b)))
                    if b>a:up=True
                    else:down=True
                if up and down:break
            if up and down:break
        assert up and down
    dest=Path(__file__).with_name("r2_ray_geometry_results.json")
    dest.write_text(json.dumps(dict(exact_kernel_cases=rows,add_reading=results),indent=2)+"\n",encoding="utf-8")
    print("strict minor checks", sum(row["minors_checked"] for row in rows))
    for row in results:
        print(row["centre"],row["times"],row["added_time"],sqrt(float(F(row["before"]))),sqrt(float(F(row["after"]))))

if __name__=="__main__":
    main()
