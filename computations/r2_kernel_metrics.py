"""Controlled non-Euclidean and correlated Stieltjes resolution cases (exact)."""
import json
from pathlib import Path
import sympy as sp

R=sp.Rational
x=sp.Symbol("x")


def certificate(poly,t):
    return sp.Matrix([poly.subs(x, -1/u)/sp.prod(1-v/u for v in t if v != u) for u in t])


def readings(k,t):
    return sp.Matrix([1/(1+u*k) for u in t])


def sharp_other_norms():
    t = [R(1),R(3)]
    D=sp.prod(1+u*x for u in t)
    j1 = sp.Matrix([-u/(1+u)**2 for u in t])
    j2 = sp.Matrix([u**2/(1+u)**3 for u in t])
    rows={}
    for label,c,norm,dual in [
        ("one",R(1,2),lambda v:sum(abs(s) for s in v),lambda v:max(abs(s) for s in v)),
        ("infinity",R(17,28),lambda v:max(abs(s) for s in v),lambda v:sum(abs(s) for s in v))]:
        gamma=norm(j2+c*j1)
        b0=certificate((x-1)**2,t)
        assert b0.dot(j1)==0 and b0.dot(j2)/dual(b0)==gamma
        cases=[]
        for n in [16,64,256,1024,16384,1048576,16777216]:
            h=R(1,n)
            z,s=1+h,1-h+2*c*h**2
            upper=norm((readings(z,t)+readings(s,t))/2-readings(1,t))
            poly=(x-s)**2
            g=poly/D
            lower=(g.subs(x,z)/2-g.subs(x,1))/dual(certificate(poly,t))
            assert 0<lower<=upper
            cases.append({"h":str(h),"exact_lower":str(lower),"exact_upper":str(upper),
                         "lower_over_prediction":float(lower/(h*h*gamma)),
                         "upper_over_prediction":float(upper/(h*h*gamma))})
        rows[label]={"gamma":str(gamma),"cases":cases}
    return rows


def remote_case(t,site):
    # Write a potential with exactly the specified centre and contact.
    D=sp.prod(1+u*x for u in t)
    remote_factor=x if site==0 else (x-site)**2
    scale=D.subs(x,1)/remote_factor.subs(x,1)
    poly=(x-1)**2*remote_factor*scale
    b=certificate(poly,t)
    j1=sp.Matrix([-u/(1+u)**2 for u in t])
    j2=sp.Matrix([u**2/(1+u)**3 for u in t])
    rem=readings(site,t)-readings(1,t)
    coeff=R(1,4)
    r=j2+coeff*rem
    W=b*b.T+sp.eye(len(t))-r*r.T/(r.dot(r))
    assert b.dot(j1)==0 and b.dot(j2)==1 and b.dot(rem)==0
    assert W*r==b and all(W[:i,:i].det()>0 for i in range(1,len(t)+1))
    sigma=W.inv()
    gloc2=(j2.T*W*j2)[0]-(j2.T*W*j1)[0]**2/(j1.T*W*j1)[0]
    assert gloc2>1
    cases=[]
    for n in [16,64,256,1024,16384,1048576,16777216]:
        h=R(1,n)
        z,s=1+h,1-h
        p=coeff*h*h
        d=readings(z,t)/2+(R(1,2)-p)*readings(s,t)+p*readings(site,t)-readings(1,t)
        upper2=(d.T*W*d)[0]
        spoly=(x-s)**2*remote_factor*scale
        gs=spoly/D
        bs=certificate(spoly,t)
        margin=gs.subs(x,z)/2-gs.subs(x,1)
        assert margin>0
        lower2=margin**2/(bs.T*sigma*bs)[0]
        assert 0<lower2<=upper2
        cases.append({"h":str(h),"exact_lower_squared":str(lower2),
                      "exact_upper_squared":str(upper2),
                      "lower_over_prediction":float(sp.sqrt(lower2)/h**2),
                      "upper_over_prediction":float(sp.sqrt(upper2)/h**2)})
    return {"gamma":1,"gamma_local_squared":str(gloc2),"contact":str(site),
            "remote_coefficient":str(coeff),"precision":[list(map(str,row)) for row in W.tolist()],
            "cases":cases}


def main():
    data={"norms":sharp_other_norms(),
          "correlated_endpoint":remote_case(list(map(R,(1,2,3))),R(0)),
          "correlated_interior":remote_case(list(map(R,(1,2,3,4))),R(3))}
    Path(__file__).with_name("r2_kernel_metric_results.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    for label, row in data["norms"].items():
        print(label,row["gamma"],row["cases"][-1]["lower_over_prediction"],row["cases"][-1]["upper_over_prediction"])
    for label in ["correlated_endpoint","correlated_interior"]:
        print(label,data[label]["gamma_local_squared"],data[label]["cases"][-1]["lower_over_prediction"],data[label]["cases"][-1]["upper_over_prediction"])


if __name__=="__main__":
    main()