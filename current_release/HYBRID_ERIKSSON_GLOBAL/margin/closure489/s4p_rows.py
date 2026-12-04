"""Cross two iid quartets to localize the mass of one-edge, 2K2 and P4."""
import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from b4west_audit import joint
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import math,json,hashlib,itertools,numpy as np
HERE=Path(__file__).resolve().parent
H=HERE.parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
@lru_cache(None)
def floor_registry():
    z=json.loads((HERE/'s4p_floor_sources.json').read_bytes())
    for rr in z['uniform']+z['regions']:assert sha(H/rr['path'])==rr['sha']
    return z
@lru_cache(None)
def floor_at(b,l,h):
    b,l,h=map(F,(b,l,h));certs=floor_registry()
    used=[r for r in certs['uniform'] if F(r['b'])<=b]
    I=max([F(r['I']) for r in used],default=F(0))
    regions=[r for r in certs['regions'] if F(r['b'])<=b and F(r['rho'][0])<=l<h<=F(r['rho'][1])]
    while True:
        v=max([F(r['cut'][1]) for r in regions if F(r['cut'][0])<=I]+[I])
        if v==I:return I
        I=v
FIRST=('S','N','L','LR','U','UT','UR');SECOND=('box','sql','sqm','sqh','lo','hi','S','N','L','LR','U','UT','UR')
def keys():return ['S4P_'+a+'_'+b for a in FIRST for b in SECOND if b not in FIRST or FIRST.index(b)>=FIRST.index(a)]
def _n(xs):return np.array([F(t) for t in xs],dtype=object)
@lru_cache(None)
def factors(l,h,I):
    # rho2 is the ordered disjoint-edge moment on the four sampled positions.
    rho=_n([0,'1/3','2/3','1/6','1/2','1/3','1/2'])
    rho2=_n([0,'1/3','2/3',0,'1/3',0,0]);one=_n([1]*7)
    S=_n([0,1,0,1,1,0,0]);p2=_n([0,1,0,0,0,0,0])
    rows={'S':S,'N':one-S,'L':S-12*I*(1-h),'LR':S-p2-12*I*(1-rho),'lo':rho-l,'hi':h-rho}
    rows['box']=(l+h)*rho-rho2-l*h
    for label,t in [('sql',l),('sqm',(l+h)/2),('sqh',h)]:rows[label]=rho2-2*t*rho+t*t
    choices=[]
    for u in (F(1,4),F(7,24),F(1,3),F(3,8)):
        t=F(1,6);lam=(24-24*u)/(1+4*t-2*u);d=(18-lam)/2
        assert lam>=12 and 0<=d<3
        a=lam*t*t;bb=6-lam*(2*t+t*t)+(lam-12)*u*u;c=d-3
        vertex=max(l,min(h,-bb/(2*c)));val=a+bb*vertex+c*vertex**2
        choices.append((val,u,a,bb,c,d))
    val,u,a,bb,c,d=min(choices)
    rows['U']=val-S;rows['UT']=val-S-d*p2/3;rows['UR']=a+bb*rho+c*rho2-S-d*p2/3
    return rows,(val,u,a,bb,c,d)
@lru_cache(None)
def _exact(key,b,l,h,I):
    tok=key.split('_')
    if len(tok)!=3 or tok[0]!='S4P' or tok[1] not in FIRST or tok[2] not in SECOND:raise ValueError('unknown S4P factors')
    if not (F(0)<b and 8*b<=l<h<=F(1,2) and 0<=I<=F(1,25)):raise ValueError('invalid beta, density or floor')
    if set(tok[1:])&{'L','LR'} and I>floor_at(b,l,h):raise ValueError('floor exceeds available verified premises on this closed interval')
    rs,_=factors(l,h,I)
    prod=np.outer(rs[tok[1]],rs[tok[2]]).ravel()
    den=math.lcm(*(x.denominator for x in prod));num=np.array([int(x*den) for x in prod],dtype=object)
    out=joint().reshape(410,49).astype(object)@num
    return out,70*den
def row(key,b,l,h,I):
    out,d=_exact(key,*map(F,(b,l,h,I)));return key,out.copy(),d

