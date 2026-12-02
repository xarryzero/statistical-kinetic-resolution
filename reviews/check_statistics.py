"""Independent numerical checks of the reported Gaussian examples. No fitting code is imported."""
import csv
import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.stats import chi2, ncx2, norm


def main():
    root=Path(__file__).resolve().parents[1]
    source=root/"applications"/"synthetic"
    def read(name):
        with (source/name).open(encoding="utf8") as f:
            return list(csv.DictReader(f))
    power=read("synthetic_power.csv")
    data=read("synthetic_distances.csv")
    max_gap=0.
    inside=0
    checked=0
    worst=0.
    for row in data:
        rho,h=map(float,(row["rho"],row["h"]))
        n=int(row["N_vectors"])
        covariance=np.array([[.10**2,rho*.10*.09],[rho*.10*.09,.09**2]])
        precision=np.linalg.inv(covariance)
        y0=np.array([.5,.25])
        z=.5*math.exp(-h)
        def objective(x):
            u=(np.array([x,x*x])+np.array([z,z*z]))/2-y0
            return u@precision@u
        # The columns in the manuscript used stationarity; here refine a direct grid search.
        grid=np.linspace(0,1,10001)
        imin=np.argmin([objective(v) for v in grid])
        best=minimize_scalar(objective,bounds=(grid[imin-1],grid[imin+1]),method="bounded",
                             options={"xatol":1e-15})
        d=math.sqrt(best.fun)
        max_gap=max(max_gap,abs(d-float(row["distance"])))
        power_matched=norm.sf(norm.isf(.05)-math.sqrt(n)*d)
        power_omnibus=ncx2.sf(chi2.ppf(.95,2),2,n*d**2)
        threshold=(norm.ppf(.95)+norm.ppf(.80))**2/(d*d)
        assert math.ceil(threshold)==n
        for p in power:
            if float(p["h"])!=h or float(p["rho"])!=rho or p["method"]=="one_rate_LS_GOF":
                continue
            target=.05 if p["truth"]=="simple_null" else (power_matched if p["method"]=="matched_one_sided" else power_omnibus)
            err=float(p["reject_rate"])-target
            zmc=abs(err)/math.sqrt(target*(1-target)/40000)
            worst=max(worst,zmc)
            checked+=1
            inside+=int(float(p["exact_MC_95_low"])<=target<=float(p["exact_MC_95_high"]))
    assert max_gap<1e-11 and worst<4
    result={"independent_distance_cases":len(data),"max_distance_difference":max_gap,
            "pointwise_MC_95_intervals_checked":checked,"intervals_covering_prediction":inside,
            "max_abs_binomial_MC_standard_errors":worst,"integer_budgets_checked":len(data)}
    (Path(__file__).with_name("check_statistics.json")).write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print(result)


if __name__=="__main__":
    main()
