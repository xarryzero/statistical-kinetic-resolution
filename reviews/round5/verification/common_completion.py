"""Exact, off-diagonal moment completion for the newly isolated local lemma.
Reference gap h^4, smaller weight h^6, nonzero lower offsets, and nonzero
remote reserve. All acceptance decisions are made with fractions.
"""
from fractions import Fraction as F
import json

def case(h):
    x,y,z=-h,-h+h**4,h
    w=h**6
    lam=F(1,2)
    ell=(z-y)/(x-y)
    omega=1/(ell**2/w+(1-ell)**2/(1-w))
    d2=((z-x)*(z-y))**2*omega
    delta=lam/(1-lam)*d2
    tau=2*delta
    a=lam*omega/(1-tau)
    raw=[w*x**i+(1-w)*y**i for i in range(5)]
    u=[0,F(1,3),-F(2,5),F(3,7)]
    s=[raw[i]+delta*u[i]-a*z**i for i in range(4)]
    det=s[0]*s[2]-s[1]**2
    assert s[0]>0 and det>0 and 0<a<1
    # Q=X²+bX+c is orthogonal to 1,X for the residual functional.
    c=(s[1]*s[3]-s[2]**2)/det
    b=(s[1]*s[2]-s[0]*s[3])/det
    s4=-c*s[2]-b*s[3]
    top=(s4+a*z**4-raw[4])/delta
    def poly(t): return t*t+b*t+c
    assert 0<b*b-4*c and -4*h<-b/2<4*h
    assert poly(-4*h)>0 and poly(4*h)>0 and poly(z)!=0
    m=s[1]/s[0]
    # mean between the two real roots implies both spectral masses positive.
    assert poly(m)==-det/s[0]**2<0
    assert s[2]+b*s[1]+c*s[0]==s[3]+b*s[2]+c*s[1]==0
    assert s4+b*s[3]+c*s[2]==0 and (1-tau)*a==lam*omega
    assert abs(top-1)<5*h
    return {"h":str(h),"relative_top_error_over_h":float(abs(top-1)/h),
            "physical_root_radius_bound":"4h","all_exact_checks":"passed"}
if __name__=="__main__":
    print(json.dumps([case(F(1,m)) for m in (32,128,1024,8192,65536)],indent=2))
