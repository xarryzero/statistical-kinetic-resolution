"""Verify the endpoint coefficient and falsify the former one at a physically attained box corner."""
from fractions import Fraction as F

def verify(x, z, y, a, yp, lower):
    t=(1,2)
    poles=tuple(-F(1,i) for i in t)
    def den(s): return (1+s)*(1+2*s)
    def obs(s): return (1/(1+s),1/(1+2*s))
    def scalar(weights, values): return sum(w*v for w,v in zip(weights, values))
    u,v=obs(z); p,s=obs(y)
    A=a
    U,V=(a*u+(1-a)*p, a*v+(1-a)*s)
    assert 0<a<1 and y>0 and x>0 and z>0 and z!=y
    eta=(z-x)**2
    mean=obs(x)
    widths=((mean[0]-U)/eta,(V-mean[1])/eta)
    assert all(i>0 for i in widths)
    # The coefficients of D(z) (k-y)^2/[D(k) (z-y)^2], constructed using residues.
    factor=den(z)/(z-y)**2
    penalty=factor/2
    c1=-factor*(-1-y)**2
    c2=2*factor*(-F(1,2)-y)**2
    assert c1<0<c2 and penalty+c1*U+c2*V==a
    assert all(penalty+scalar((c1,c2),obs(k))==factor*(k-y)**2/den(k) for k in [F(0),x,z,y,yp])
    # A second law has unchanged readings U,V and strictly positive tail.
    pp,ss=obs(yp); det=u*ss-v*pp
    aa=(U*ss-V*pp)/det
    bb=(u*V-v*U)/det
    tail=1-aa-bb
    assert min(aa,bb,tail)>0 and aa*u+bb*pp==U and aa*v+bb*ss==V
    slack=A-aa-tail*penalty
    old=A-aa-tail*2*penalty
    assert slack>0>old
    # Verify the two sufficient small-spacing inequalities in the theorem's proof
    # without square roots. For r=1, pi=1, omega=1/D(x) and epsilon=|z-x|.
    C=widths[0]*(poles[0]-x)**2+2*widths[1]*(poles[1]-x)**2
    xi=eta*C/((z-x)**2/den(x)); f=xi/(1+xi); eps=abs(z-x)
    small1=2*f**2*(2+xi)*(eps/lower)**2 < ((1-f)/2)**2
    small2=eps**2*xi < (lower*(1-f)/2)**2
    return dict(slack=slack, old=old, xi=xi, small=small1 and small2)

if __name__=="__main__":
    a=verify(F(1),F(2),F(1,2),F(11,21),F(51,100),F(1,2))
    assert a["slack"]==F(1,9387) and a["old"]==F(-148,9387)
    print("Finite support example: corrected slack 1/9387; former slack -148/9387.")
    for h in (F(1,100),F(1,10000),F(1,1000000)):
        b=verify(F(1),1+h,1-h,F(1,2)+F(7,24)*h,1-h+h**3,F(1,2))
        assert b["small"] and F(1,10)<b["xi"]<10
        print(f"h={h}: signed slacks verified; xi={b['xi']}; both support margins hold.")
