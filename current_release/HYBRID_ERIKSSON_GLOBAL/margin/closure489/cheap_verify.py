from pathlib import Path
import math,json,os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[k]='1'
from fractions import Fraction as Q
h=Path(__file__).resolve().parent
load=lambda f:json.loads((h/f).read_bytes())
r=load('cheap_stability.json')['9']
t=Q(23999999,10**9);I=Q(1,25);M=Q(203,2000);p=Q(3,125)
assert Q(r['t'])==t and Q(r['delta'])==p-t and Q(r['spread_x'])**2*Q(27,80)>=p-t
assert Q(r['sharp_low_gap'])<=4*M*M-(M-4*t+(4*t+M)**2/(1+4*t)) and Q(r['sharp_low_gap'])>Q(119,1000000)
# Deliberately coarser enclosure, without taking any square root.
xl=Q(399945,10**6);xh=Q(400055,10**6);yl=1-xh;yh=1-xl;kl=Q(1,2)-xh;kh=Q(1,2)-xl
assert min((Q(2,5)-xl)**2,(xh-Q(2,5))**2)*Q(27,80)>=p-t
psi=lambda x:x*(Q(1,2)-x)/2
rl=Q(19199,100000);rh=Q(2001,10000);q=kh/yl
assert rl<=8*t and rh>=2*(I+psi(xl)-t)/yl**2 and q<rl
g=Q(119,10**6);sigma=Q(28,10**9);assert sigma*yl**2*kl>=p-t
pl=Q(48,10**6);assert pl*g>=rh*sigma
eps=Q(85,10**6);assert eps-rh*pl>=0 and (eps-rh*pl)**2>=rh*sigma
L=(t/xh-I)/(xl*kh)*(1-q*pl/rl)-eps/rl
D=rh*(1-2*L)+2*eps
Hb=(D+2*eps)/rl
sq=2*rl-4*D-(8*D+eps)/rl
new=xh**2*Hb/2+yh**2*D/2+xh*yh*(1+2*Hb-sq)/4
old=t/xh-psi(xl)
assert Q(4991,10000)<L<Q(1,2) and D<Q(55,100000) and new<Q(395,10000)<Q(399,10000)<old
for graph in load('two_root_witnesses.json'):
 for a,b in zip(graph['actual'],graph['bounds']):assert Q(a)<=Q(b)
 assert Q(graph['corr2'])>=Q(graph['correlation_floor'])
out=dict(t=str(t),arithmetic='independent coarser outer bounds, no square roots and no imports from the search',
        coarse_new=str(new),coarse_min=str(old),gap=str(old-new),root_controls=len(load('two_root_witnesses.json')))
(h/'cheap_replay.json').write_text(json.dumps(out,indent=2))
print(float(new),float(old),out['root_controls'])

