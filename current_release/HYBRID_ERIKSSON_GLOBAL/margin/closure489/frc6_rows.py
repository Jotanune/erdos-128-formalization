"""Two free sites after six induced roots, with one fractional signature."""
import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='3'
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
import hashlib, gzip, pickle, math, json, itertools
import numpy as np
from scipy import sparse
HERE=Path(__file__).resolve().parent
H=HERE.parents[1]
get=lambda p: json.loads(p.read_bytes())
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def emit(name,data):(HERE/name).write_text(json.dumps(data,default=str,indent=2),encoding='utf-8')
@lru_cache(None)
def tables():
    with gzip.open(H/'global/gram.pkl.gz','rb') as f:gram=pickle.load(f)
    with gzip.open(H/'c2_global/localcut.pkl.gz','rb') as f:edges=pickle.load(f)
    masks=get(H/'audit/bridge_tables.json')['graph6_masks']
    out=[]
    for t,code in enumerate(masks):
        pairs=list(itertools.combinations(range(6),2))
        signs=[m for m in range(64) if all(not(1&(code>>k) and 1&(m>>a) and 1&(m>>b)) for k,(a,b) in enumerate(pairs))]
        E=sparse.csr_matrix(edges[t]);M=gram[6,t].tocsr()
        assert E.shape==M.shape==(410,len(signs)**2)
        assert not E[:,[i*(len(signs)+1) for i in range(1,len(signs))]].nnz
        out.append((E,M,signs))
    return out
@lru_cache(None)
def registry():
    assert sha(HERE/'s4p_floor_sources.json')=='b31cd4f7879dd6c9d1b5f781257f245143869df45c0a55d8b7cb0893eeffb62d'
    data=get(HERE/'s4p_floor_sources.json')
    for s in data['uniform']+data['regions']:assert sha(H/s['path'])==s['sha']
    return data
@lru_cache(None)
def floor_at(b,l,h):
    data=registry()
    known=max([F(x['I']) for x in data['uniform'] if F(x['b'])<=b]+[F(0)])
    regs=[s for s in data['regions'] if F(s['b'])<=b and F(s['rho'][0])<=l<h<=F(s['rho'][1])]
    while True:
        v=max([F(s['cut'][1]) for s in regs if F(s['cut'][0])<=known]+[known])
        if known==v:return v
        known=v
def coef(mode,b,h,I):
    if mode=='MC':return F(1,4),-I,F(1,4),F(0)
    ell=F(mode);assert ell>0 and h>=8*b
    return F(1,4),(h/2-4*b)*ell/2-2*b,F(1,4),(h/2-4*b)/(2*ell)-2*b
def parse(key):
    family,t,mode,q,sg=key.split('_');assert family=='FRC6' and set(sg)<=set('+-')
    t=int(t);assert 0<=t<38
    rate=F(q.replace('d','/'));assert abs(rate)<=1
    assert len(sg)+1==len(tables()[t][2]);return t,mode,rate,sg
def projected(s,c):
    co=s.tocoo();z=np.zeros(410,dtype=object);np.add.at(z,co.row,co.data.astype(object)*c[co.col]);return z
def row(key,b,l,h,I):
    b,l,h,I=map(F,(b,l,h,I));assert 0<b and 8*b<=l<h<=F(1,2) and 0<=I<=F(1,25)
    t,mode,q,sign=parse(key)
    if mode=='MC' and I>floor_at(b,l,h):raise ValueError('unsupported cut floor on this density interval')
    E,M,_=tables()[t];den=q.denominator;v=np.array([q.numerator]+[den if s=='+' else -den for s in sign],dtype=object)
    a,c,f,k=coef(mode,b,h,I);D=math.lcm(*(x.denominator for x in (a,c,f,k)));pair=np.outer(v,v).ravel()
    e=int(a*D)*den**2+int(f*D)*pair;m=int(c*D)*den**2+int(k*D)*pair
    return key,projected(E,e)+projected(M,m),D*den**2*40320
def key_of(t,mode,v,s):return f'FRC6_{t}_{mode}_{str(v).replace("/","d")}_'+''.join('+' if x>0 else '-' for x in s)

