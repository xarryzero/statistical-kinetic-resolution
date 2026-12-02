"""Numerical probes of optimal condition-limited covariance. See r2_ray_geometry.py
for the separate exact ordered-minor checks. Requires NumPy and SciPy."""
from pathlib import Path
from math import factorial,log
import json
import numpy as np
from scipy.linalg import null_space
from scipy.optimize import nnls

ROOT = Path(__file__).resolve().parent
rng = np.random.default_rng(19281)

def problem(times,r):
    t=np.asarray(times,dtype=float)
    center=log(2)
    f=np.exp(-t*center)
    jets=np.stack([f*(-t)**j/factorial(j) for j in range(1,2*r+1)],axis=1)
    Q=null_space(jets[:,:-1].T)
    a=Q.T@jets[:,-1]
    a=a/np.linalg.norm(a)
    rays=[]
    for k in np.r_[0,np.linspace(.03,.48,10),np.linspace(1.1,5,14),np.inf]:
        b=Q.T@(np.exp(-t*k)-f)
        rays.append(b/np.linalg.norm(b))
    return a,np.stack(rays,axis=1)

def distortion(G,a,rays):
    L=np.linalg.cholesky(G).T
    _,res=nnls(L@rays,-L@a,maxiter=5000)
    return float(np.dot(L@a,L@a)/res**2)

def run():
    data=[]
    for times,r in [([1,2,3],1),([1,2,4],1),([1,2,3,4],1),
                    ([.5,1,2,4,6],2),([.5,1,2,4,6,9],2),
                    ([.3,.7,1.5,2.5,4.5,6,8.5,14],3)]:
        a,rays=problem(times,r)
        endcos=np.minimum(a@rays[:,0],a@rays[:,-1])
        assert min(a@rays)>endcos-1e-8
        b=rays[:,0] if a@rays[:,0]<a@rays[:,-1] else rays[:,-1]
        q=(a-b)/np.linalg.norm(a-b)
        for cap in (2,10,100,1000):
            z=(cap-1)/(cap+1)
            pred=1/(1-(max(0,z-endcos)/(1-z*endcos))**2)
            worst=distortion(np.eye(len(a))+(cap-1)*np.outer(q,q),a,rays)
            assert np.isclose(worst,pred,rtol=3e-8)
            trial=[]
            for _ in range(12):
                O,_=np.linalg.qr(rng.normal(size=(len(a),len(a))))
                G=(O*np.geomspace(1,cap,len(a)))@O.T
                trial.append(distortion(G,a,rays))
            assert max(trial)<pred+1e-7
            data.append(dict(times=times,r=r,c=float(endcos),cap=cap,worst=worst,
                             sharp=float(pred),random_max=max(trial),random_draws=len(trial)))
    (ROOT/"r2_condition_results.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print(len(data),"extremizing comparisons;",sum(x["random_draws"] for x in data),"random metrics.")
if __name__=="__main__":
    run()