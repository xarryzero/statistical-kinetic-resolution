"""Independent calculations for the phase 6 author-side acceptance audit."""
import json
from pathlib import Path
import mpmath as mp
import sympy as sp
import sys

mp.mp.dps=70
s=mp.mpf
h=s('0.35')
f=s('0.5')*mp.exp(-h)
cov=mp.matrix([[s('0.01'),s('0.0063')],[s('0.0063'),s('0.0081')]])
metric=cov**-1
def residual(a):
    return mp.matrix([(f+a-1)/2,(f*f+a*a-s('0.5'))/2])
def distance_squared(a):
    r=residual(a)
    return (r.T*metric*r)[0]
opt=mp.findroot(lambda x: mp.diff(distance_squared,x),(s('0.55'),s('0.75')))
normal=metric*residual(opt)
assert abs(normal[0]+2*opt*normal[1])<s("1e-60") and normal[1]>0 and 0<opt<1
exact_distance=mp.sqrt(distance_squared(opt))
c=mp.matrix([-4,4])
leading_distance=h**2/mp.sqrt((c.T*cov*c)[0])
quantile=lambda p:mp.sqrt(2)*mp.erfinv(2*s(p)-1)
zalpha,zpow=quantile('.95'),quantile('.8')
rep=tuple(int(mp.ceil(((zalpha+zpow)/dist)**2)) for dist in (exact_distance,leading_distance))
power=(1+mp.erf(((zalpha+zpow)/mp.sqrt(5)-zalpha)/mp.sqrt(2)))/2
assert rep==(106,37) and abs(power-s('0.2970623874546385'))<s('1e-15')
Q=sp.Rational
x=sp.Symbol('x')
obs=lambda k:sp.Matrix([1/(1+k),1/(1+2*k)])
v=Q(2)
y=Q(1,2)
a=Q(11,21)
readings=a*obs(v)+(1-a)*obs(y)
eta=sp.Matrix.hstack(obs(v),obs(Q(51,100)))
other=eta.inv()*readings
tail=1-sum(other)
assert min(*other,tail)>0
fcn=sp.apart((1+v)*(1+2*v)/(v-y)**2*(x-y)**2/((1+x)*(1+2*x)),x)
constant=sp.limit(fcn,x,sp.oo)
assert fcn.subs(x,v)==1 and fcn.subs(x,y)==0
assert a-other[0]-tail*constant==Q(1,9387) and a-other[0]-tail*2*constant==Q(-148,9387)
result={'companion_site':mp.nstr(opt,26), 'supporting_quadratic_positive_coefficient':mp.nstr(normal[1],26),'finite_distance':mp.nstr(exact_distance,26),'leading_distance':mp.nstr(leading_distance,26),'replicates':rep,'limiting_power':mp.nstr(power,26),'stieltjes_constant':str(constant),'stieltjes_corner':list(map(str,readings)),'stieltjes_corrected_slack':str(a-other[0]-tail*constant),'stieltjes_old_slack':str(a-other[0]-tail*2*constant)}
Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
print(json.dumps(result))
