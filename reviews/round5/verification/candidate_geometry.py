"""Independent reconstruction of the physical shear certificates and endpoint metrics."""
from fractions import Fraction as F
from pathlib import Path
from math import sqrt,isclose
from statistics import NormalDist
import json
import sympy as sp

ROOT=Path(__file__).resolve().parents[3]
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def shear():
    rows=json.loads((ROOT/"computations/correlated_cubic_results.json").read_text())["rows"]
    widths=[]
    for case in rows:
        lam,h,s,p,t=(F(case[key]) for key in ("lambda","h","primal_companion_node","primal_endpoint_mass","dual_double_contact_node"))
        assert min(lam,1-lam-p,p)>0 and -F(1,2)<s<F(1,2) and -F(1,2)<h<F(1,2)
        moments=[lam*h**j+(1-lam-p)*s**j+p/F(2)**j for j in (1,2,3)]
        x,y,z=moments
        upper_sq=x*x+(y-4*z)**2+z*z
        b=(-2*t-2*t*t,1+4*t,2+16*t)
        # power-basis coefficients of b.T_c(y)+t^2 agree with (1-2y)(y-t)^2.
        assert (t*t,b[0],b[1],-4*b[1]+b[2])==(t*t,-2*t-2*t*t,1+4*t,-2)
        numerator=lam*(1-2*h)*(h-t)**2-t*t
        assert numerator>0
        lo,hi=case["scaled_distance_times_1e18"]
        scale=lam*h*h/(1-lam)
        assert (F(lo,10**18)*scale)**2<=numerator**2/dot(b,b)<=upper_sq<=(F(hi,10**18)*scale)**2
        widths.append(hi-lo)
    assert len(rows)==24 and max(widths)==1
    normal=NormalDist()
    power=normal.cdf((normal.inv_cdf(.95)+normal.inv_cdf(.80))/sqrt(5)-normal.inv_cdf(.95))
    assert round(power,3)==.297
    return {"physical_brackets":len(rows),"largest_bracket_width":1e-18,"global_over_local":1/sqrt(5),"leading_budget_factor":5,"limiting_power":power}

def endpoints(times):
    # For the log 2 central rate and integer times, the jets and endpoint
    # differences are rational in physical rate coordinates (including the 2!).
    f=[F(1,2)**t for t in times]
    d=[-t*v for t,v in zip(times,f)]
    def project(x):
        q=dot(d,x)/dot(d,d)
        return [a-q*b for a,b in zip(x,d)]
    v=project([x*t*t/2 for x,t in zip(f,times)])
    rays=[project([1-x for x in f]),project([-x for x in f])]
    cos2=[dot(v,s)**2/(dot(v,v)*dot(s,s)) for s in rays]
    assert all(dot(v,s)>0 for s in rays)
    c=sqrt(min(cos2))
    if c==1: return {"times":times,"endpoint_cos2":list(map(str,cos2)),"Kcrit":"infinity","B100":1}
    K=100
    a=[float(x)/sqrt(dot(v,v)) for x in v]
    b=rays[cos2.index(min(cos2))]
    b=[float(x)/sqrt(dot(b,b)) for x in b]
    q=[x-y for x,y in zip(a,b)]
    def inner(x,y):
        return dot(x,y)+(K-1)*dot(q,x)*dot(q,y)/dot(q,q)
    rho=max(0,-inner(a,b)/inner(b,b))
    res=[x+rho*y for x,y in zip(a,b)]
    value=inner(a,a)/inner(res,res)
    e=(K-1)/(K+1)
    expected=1/(1-(max(0,e-c)/(1-e*c))**2)
    assert isclose(value,expected,rel_tol=3e-14)
    return {"times":times,"endpoint_cos2":list(map(str,cos2)),"cstar":c,"Kcrit":(1+c)/(1-c),"B100":value,"attaining_rho":rho,"design_ceiling":(K+1)**2/(4*K)}

def joint():
    e=sp.symbols("epsilon",positive=True)
    R=sp.Rational
    C=sp.Matrix([[1,R(7,8),R(17,32)],[R(7,8),1,R(7,8)],[R(17,32),R(7,8),1]])
    J=sp.Matrix([[-1,1,0],[R(3,4),-R(3,2),1]])
    g=J[0,:].T-4*J[1,:].T
    b=J[0,:].T-2*J[1,:].T
    assert C*g==sp.zeros(3,1) and C.rank()==2 and C.is_positive_semidefinite
    assert 16*C*b==sp.Matrix([-1,1,R(11,4)]) and (b.T*C*b)[0]==R(1,16)
    S=sp.simplify(J*((1-e)*C+e*sp.eye(3))*J.T)
    assert sp.factor(S.det()-e*(81+83*e)/64)==0
    assert sp.simplify(S[0,1]-2*S[1,1]-(1-317*e)/32)==0 and sp.simplify(S[0,1]+2*S[1,1]-(3+169*e)/32)==0
    assert sp.simplify(((S[0,1]-2*S[1,1])**2/S.det())-(1-317*e)**2/(16*e*(81+83*e)))==0
    # The pseudoinverse acts as the inverse on the positive plane.
    assert ((16*C*b).T*C.pinv()*(16*C*b))[0]==16
    return {"fixed_diagonal_switch":"1/317","scaled_budget_limit":"1/1296","exact_null_vector":[-4,7,-4],
            "normalized_raw_witness":["-1","1","11/4"],"limiting_squared_cost":16}

if __name__=="__main__":
    grids=[endpoints(t) for t in ([1,2],[1,2,3],[1,2,4])]
    assert grids[1]["endpoint_cos2"][1]=="1849/2013" and grids[2]["endpoint_cos2"][1]=="361/442"
    print(json.dumps({"shear":shear(),"grids":grids,"singular":joint()},indent=2))

