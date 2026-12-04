import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS'): os.environ[key]='1'
import sys,math,json,itertools
from pathlib import Path
from fractions import Fraction as F
import numpy as np
from scipy import sparse
from functools import lru_cache
work=Path(__file__).resolve().parent
h=work.parents[1];sys.path.insert(0,str(h/'sources/second/verify'))
from verify_zero_float import gen_tf_graphs_up_to
TYPES=gen_tf_graphs_up_to(4)[4][1]
lines={'flat':(F(2,47),F(0)),'high':(F(49741,943525),F(-1200,37741)),'diluted':(F(443,12275),F(12,491)),'random':(F(0),F(1,4))}
def masks(t):return np.array([s for s in range(16) if all(not(t[i][j] and s>>i&1 and s>>j&1) for i,j in itertools.combinations(range(4),2))])
def signs(n):return np.column_stack((np.ones(1<<(n-1)),1-2*((np.arange(1<<(n-1))[:,None]>>np.arange(n-1))&1)))
def coords(s,g,a,d,I):
    return -2*I+2*a*np.outer(s,s),.5*(1+np.outer(g,g))+(-.5+2*d)*np.outer(s,s)
def search(tag,I,cap=100):
    path=h/'c4_master'/(tag+'_primal.npz')
    inp=np.load(path)['primal']
    raw=[max(F(0),F.from_float(float(e))) for e in inp]
    d0=math.lcm(*(x.denominator for x in raw));num=np.asarray([int(x*d0) for x in raw],dtype=object)
    tot=int(num.sum());p=np.array([float(i/tot) for i in num])
    rng=np.random.default_rng(128);cand={};cost=0
    for ti,t in enumerate(TYPES):
        ms=masks(t);n=len(ms);H=sparse.load_npz(h/'global'/f'hist_4_{ti}.npz');E=np.asarray(p@H).reshape(2,n,n,n,n)/40320;K=E.sum(axis=0);E=E[1]
        common=-2*float(I)*K.sum(axis=(0,1))+E.sum(axis=(0,1))/2
        residuals=set()
        for rootset in range(1,16):
            residuals.add(tuple(ms&rootset==0))
            residuals.add(tuple(ms&rootset!=0))
        for s in ms:residuals.add(tuple(ms==s))
        # For the two matching edges, also try the four-cell intersection and its complement.
        for u,v in itertools.combinations(range(4),2):
            a,b=[j for j in range(4) if j not in (u,v)]
            if t[u][v] and t[a][b]:
                U=(ms&((1<<u)|(1<<v))!=0)&(ms&((1<<a)|(1<<b))!=0)
                residuals.update((tuple(U),tuple(~U)))
        for sa in sorted(residuals):
            s=np.asarray(sa,dtype=float);idx=np.flatnonzero(s==0)
            if not (1<=len(idx)<=12) or s.sum()==0:continue
            bank=signs(len(idx));pats=np.zeros((len(bank),n));pats[:,idx]=bank
            pp=np.outer(s,s)
            rK=np.einsum('ij,ijkl->kl',pp,K);rE=np.einsum('ij,ijkl->kl',pp,E)
            for mode,(a,d) in lines.items():
                stat=common+2*float(a)*rK+(-.5+2*float(d))*rE
                old=common+(2*float(lines['flat'][0]))*rK-.5*rE
                for init in (np.ones(n),rng.normal(size=n)):
                    x=init;prev=None
                    for _ in range(5):
                        weighted=np.einsum('ijkl,k,l->ij',E,x,x,optimize=True)
                        k=int(np.argmin(np.einsum('ij,ij->i',pats@weighted,pats)))
                        if k==prev:break
                        prev=k;g=pats[k];M=stat+np.einsum('i,j,ijkl->kl',g,g,E,optimize=True)/2
                        ls,vec=np.linalg.eigh((M+M.T)/2);x=vec[:,0]
                        cost+=1
                        if ls[0]<-1e-14:
                            w=np.rint(x*100000).astype(np.int64)
                            if w[np.flatnonzero(w)[0]]<0:w=-w
                            kk=(ti,mode,tuple(map(int,g)),tuple(map(int,w)));cand[kk]=min(cand.get(kk,0),ls[0])
    out=[]
    for (ti,mode,g,w),v in sorted(cand.items(),key=lambda z:z[1])[:cap]:
        n=len(g);H=sparse.load_npz(h/'global'/f'hist_4_{ti}.npz').tocoo()
        def checked(label,gvec,s):
            a,d=lines[label];den=math.lcm(2,I.denominator,a.denominator,d.denominator)
            gvec=np.asarray(gvec,dtype=np.int64);s=np.asarray(s,dtype=np.int64);ww=np.asarray(w,dtype=np.int64);r=np.outer(s,s)
            k=int(-2*I*den)+int(2*a*den)*r
            edge=den//2*(1+np.outer(gvec,gvec))+int((-F(1,2)+2*d)*den)*r
            piece=np.stack((k,k+edge),axis=0).astype(object)[:,:,:,None,None]*np.outer(ww,ww)[None,None,None,:,:].astype(object)
            arr=np.zeros(410,dtype=object);np.add.at(arr,H.row,H.data.astype(object)*piece.ravel()[H.col])
            return F(int(num@arr),tot*40320*den*10**10)
        g=np.array(g);s=(g==0).astype(np.int64)
        price=checked(mode,g,s);assert price<0
        plus=checked('flat',g+s,np.zeros(n));minus=checked('flat',g-s,np.zeros(n))
        random=checked('random',g,s);flat=checked('flat',g,s)
        out.append(dict(root_type=ti,masks=masks(TYPES[ti]).tolist(),prices={k:str(x) for k,x in dict(actual=price,whole_plus=plus,whole_minus=minus,random=random,flat=flat).items()},mode=mode,policy=g.tolist(),weight=w))
    ans=dict(primal=str(path.name),floor=str(I),trials=cost,negative_candidates=len(cand),best=out)
    (work/('residue_separation_'+tag+'.json')).write_text(json.dumps(ans,indent=2)+'\n','utf8')
    print(tag,cost,len(cand),[(j['root_type'],j['mode'],{k:float(F(q)) for k,q in j['prices'].items()}) for j in out[:3]],flush=True)
if __name__=='__main__':
    for t in sys.argv[2:]:search(t,F(sys.argv[1]))

