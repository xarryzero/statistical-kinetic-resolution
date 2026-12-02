"""Produce the manuscript vector plot reproducibly from the verified formulas."""
import os
os.environ.setdefault("SOURCE_DATE_EPOCH","1796054400")
from pathlib import Path
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
ROOT = Path(__file__).resolve().parents[1]
table=json.loads((ROOT/"computations/r2_condition_results.json").read_text())
fig,axes=plt.subplots(1,2,figsize=(8.4,3.0),layout="constrained")
K=np.geomspace(1,1000,400)
e=(K-1)/(K+1)
ax=axes[0]
ax.loglog(K,(K+1)**2/(4*K),color="#797d84",ls=":",label="Design-independent bound")
for times,color in [([1,2,3],"#117184"),([1,2,4],"#bb5139")]:
    c=next(r["c"] for r in table if r["times"]==times)
    ax.loglog(K,1/(1-(np.maximum(0,e-c)/(1-e*c))**2),color=color,
              label="Times "+", ".join(map(str,times)))
    ax.scatter([(1+c)/(1-c)],[1],s=17,color=color,zorder=5)
ax.set(xlabel="Relative condition-number cap",ylabel="Worst replication factor",
       title="A   When does a remote rate matter?")
ax=axes[1]
eps=np.geomspace(1e-8,1,450)
local=np.sqrt((1+243*eps)/(eps*(81+83*eps)))
B=1+np.maximum(0,1-317*eps)**2/(16*eps*(81+83*eps))
ax.loglog(eps,local,color="#bb5139",label="Local prediction")
ax.loglog(eps,local/np.sqrt(B),color="#117184",label="Global separation")
ax.axhline(4,ls=":",c="#797d84",lw=1,label="Singular limit = 4")
ax.set(xlabel="Distance parameter from singular covariance",ylabel="Separation coefficient",
       title="B   How large is the true separation?")
for ax in axes:
    ax.spines[["top","right"]].set_visible(False)
    ax.grid(axis="y",alpha=.2)
    ax.legend(fontsize=7,frameon=False)
    ax.title.set_fontsize(10)
fig.savefig(ROOT/"r2-budget-figure.pdf",metadata={"Creator":"Research reproduction"})
