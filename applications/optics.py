"""Replay the two prespecified Kaye histograms. Supply source MAT files by --source-dir.
Run with Python 3.12, numpy 2.3.5, scipy 1.18.1. scipy proposes numeric
calibration and grid solutions; directed Decimal and Fraction certify bounds.
"""
import argparse
import hashlib
import json
import math
from decimal import Decimal as D, ROUND_CEILING, localcontext
from fractions import Fraction as F
from pathlib import Path
from urllib.request import urlopen

import numpy as np
from scipy.io import loadmat
from scipy.optimize import brentq, linprog
from scipy.special import betaincinv, xlogy, gammaln

STEP = F("0.625419675")
ALPHA = F("0.00091188")
URL = ("https://raw.githubusercontent.com/bryankaye1/bayesian-analysis-of-fluorescent-lifetime-data/"
       "f0db816995ea2aede852547dee251d82be36492e/low_photon/")
HASHES = {"currentIRF.mat":"0714ef383081ee6ce820bb832a1344282a4fcb7ee28d7513f3d78527f946b23d",
          "sampled_decay_counts50to100000_300samples.mat":"1e0388f75840e3be8738728e6b0206aa53922729af4772702799d5388f0f8d25"}
SCALE = 10**9

def data(path):
    for name, sha in HASHES.items():
        f = path/name
        if not f.is_file():
            path.mkdir(exist_ok=True,parents=True)
            f.write_bytes(urlopen(URL+name,timeout=90).read())
        assert hashlib.sha256(f.read_bytes()).hexdigest() == sha
    irf=loadmat(path/"currentIRF.mat",squeeze_me=True)
    assert np.flatnonzero(irf["decay"]).max()==1226
    assert np.min(irf["decay"])>=0 and np.allclose(irf["time"], np.arange(1,4097)*10.0067148/4096, atol=1e-12,rtol=0)
    arr=loadmat(path/"sampled_decay_counts50to100000_300samples.mat")["sampled_decay"]
    assert arr.shape==(4096,11,300)
    rows={}
    for j,n in ((8,12800),(10,100000)):
        assert np.all(arr[:,j,:].sum(axis=0)==n)
        rows[n]=[int(x) for x in arr[1280:3840,j,0].reshape(10,256).sum(axis=1)]
    return rows

def power_pos(x,j):
    out=D(1)
    while j:
        if j%2: out *= x
        j//=2
        if j: x *= x
    return out

def div_up(x):
    return D(x.numerator)/D(x.denominator)

def large_tail_bound(k,n,p,mode):
    # Upper bound on P_p[X>=k] or the finite-population Chernoff bound.
    if k==0: return D(1)
    with localcontext() as ctx:
        ctx.prec=48
        ctx.rounding=ROUND_CEILING
        if mode=="CP":
            t=D(math.comb(n,k))*power_pos(div_up(p),k)*power_pos(div_up(1-p),n-k)
            total=t
            for i in range(k,n):
                ratio=div_up(F(n-i,i+1)*p/(1-p))
                # With decreasing ratios the entire remainder is bounded by a geometric tail.
                if ratio < 1 and t < D("1e-30"):
                    # ratio is an upper bound; use 0.9,0.99,... or exact rational denominator.
                    exact=F(n-i,i+1)*p/(1-p)
                    return total+t*div_up(exact/(1-exact))
                t *= ratio
                total += t
            return total
        ph=F(k,n)
        return power_pos(div_up(p/ph),k)*(power_pos(div_up((1-p)/(1-ph)),n-k) if k<n else D(1))

def lower_endpoint(k,n,mode):
    if k==0:return F(0)
    if mode=="CP":
        v=betaincinv(k,n-k+1,float(ALPHA))
    else:
        a=k/n
        def score(p):
            return xlogy(k,p/a)+(xlogy(n-k,(1-p)/(1-a)) if k<n else 0)-math.log(float(ALPHA))
        v=brentq(score, max(1e-100, a*1e-15), a)
    p=F(max(0,math.floor(v*SCALE)-1),SCALE)
    assert large_tail_bound(k,n,p,mode) <= D("0.00091188")
    return p

def bands(row,mode):
    out=[]
    for k in row[1:]:
        n=row[0]+k
        if mode=="Hoeffding":
            half=F(1+math.isqrt(7*SCALE**2//(2*n)),SCALE)
            l=max(F(0),F(k,n)-half); u=min(F(1),F(k,n)+half)
        else:
            l=lower_endpoint(k,n,mode)
            u=1-lower_endpoint(n-k,n,mode)
        out.append((l/(1-l),min(F(1),u/(1-u)) if u<1 else F(1)))
    return out

def exp_enclose(a):
    assert 0<=a<=1
    lo=sum((-a)**j / math.factorial(j) for j in range(26))
    return (F(lo*10**14//1,10**14),F((lo+a**26/math.factorial(26))*10**14//1+1,10**14))

def positive(poly,a,b):
    # Exact midpoint Taylor bound, recursively refined.
    stack=[(a,b,0)]
    n=len(poly)-1
    while stack:
        lo,hi,depth=stack.pop()
        h=(hi-lo)/2;c=(hi+lo)/2
        t=[sum(poly[k]*math.comb(k,j)*c**(k-j) for k in range(j,n+1)) for j in range(n+1)]
        if t[0] >= sum(abs(t[j])*h**j for j in range(1,n+1)):continue
        if t[0]<0 or depth>32:return False
        stack.extend(((lo,c,depth+1),(c,hi,depth+1)))
    return True

def solve(box):
    alo,ahi=exp_enclose(STEP);blo,bhi=exp_enclose(STEP/8)
    # A positive rational survival coordinate avoids an infinite-rate atom.
    nodes=sorted({F(j,6000) for j in range(1,6001)}|{F(1,10**9),alo,bhi})
    x=np.array(nodes,float); V=x[None,:]**np.arange(1,10)[:,None]
    out=np.array([int(y<=alo or y>=bhi) for y in nodes])
    l,u=np.array(box,float).T
    result=linprog(-out,A_ub=np.r_[V,-V],b_ub=np.r_[u,-l]-1e-8,
                   A_eq=np.ones((1,len(x))),b_eq=[1],bounds=(0,None),method="highs",
                   options={"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
    if not result.success: raise ValueError(result.message)
    ids=np.flatnonzero(result.x>1e-11)
    xs=[nodes[j] for j in ids]
    ws=[F(round(z*10**13),10**13) for z in result.x[ids]]
    ws[np.argmax(ws)]+=1-sum(ws)
    assert min(ws)>0 and all(low<=sum(w*y**j for w,y in zip(ws,xs))<=high
                              for j,(low,high) in enumerate(box,1))
    upper=1-sum(w for w,y in zip(ws,xs) if y<=alo or y>=bhi)
    multipliers=-result.ineqlin.marginals
    coeff=[F(round(v*10**12),10**12) for v in [-result.eqlin.marginals[0],*(multipliers[:9]-multipliers[9:])]]
    for inc in (F(1,10**i) for i in (9,8,7,6,5,4)):
        cert=[coeff[0]+inc]+coeff[1:]
        if all(positive([cert[0]-val]+cert[1:],a,b)
               for a,b,val in ((F(0),ahi,1),(ahi,blo,0),(blo,F(1),1))):
            break
    else:raise ValueError("No global certificate")
    lower=max(F(0),1-cert[0]-sum(v*(u if v>=0 else l) for v,(l,u) in zip(cert[1:],box)))
    assert F(0)<=lower<=upper and upper-lower<F(1,10000)
    return {"first_gate_mass_1_to_8_ns":[float(lower),float(upper)],"bounds_exact":[str(lower),str(upper)],
            "global_majorant":list(map(str,cert)), "physical_nodes":list(map(str,xs)),"weights":list(map(str,ws))}

def ln_joint_e(row,tau):
    # Conditional counts given retained total. Predictive Dirichlet(1/2) on 10 cells.
    n=sum(row)
    logQ=gammaln(5)-gammaln(n+5)+sum(gammaln(v+.5)-gammaln(.5) for v in row)
    probs=np.exp(-float(STEP)*np.arange(10)/tau);probs/=sum(probs)
    return float(logQ-np.dot(row,np.log(probs)))

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--source-dir",type=Path,required=True)
    args=a.parse_args()
    output={"data_sha256":HASHES,"calibration_error_per_tail":str(ALPHA),
            "model":"finite-master Hoeffding/KL; population binomial CP and multinomial likelihood",
            "budgets":{}}
    for n,row in data(args.source_dir).items():
        br={}
        output["budgets"][n]={"draw":1,"counts":row,"log_e_pure_4.03ns":ln_joint_e(row,4.03),"results":br}
        for mode in ("Hoeffding","KL","CP"):
            box=bands(row,mode)
            br[mode]=solve(box)
            br[mode]["ratio_bands"]=[[str(l),str(u)] for l,u in box]
        ref=[float(u-l) for l,u in bands(row,"Hoeffding")]
        for mode in ("KL","CP"):
            ratio=[a/float(u-l) for a,(l,u) in zip(ref,bands(row,mode))]
            br[mode]["Hoeffding_to_recalibrated_width_min_med_max"]=[min(ratio),float(np.median(ratio)),max(ratio)]
        print(n,{k:v["first_gate_mass_1_to_8_ns"] for k,v in br.items()})
    Path(__file__).with_name("optics_results.json").write_text(json.dumps(output,indent=2)+"\n",encoding="utf8")
if __name__=="__main__":main()

