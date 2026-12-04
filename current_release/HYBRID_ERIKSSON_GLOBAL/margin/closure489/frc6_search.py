import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='3'
from frc6_rows import *
from io import BytesIO
from time import monotonic
import ctypes
ROOT=H/'c4_master';TARGETS=(F(119,5000),F(19,800))
MODES=('MC','1/28','1/16','1/12','1/8','1/6','1/4','1/3','1/2','1')
SNAPS=('p9quartic238w_141d500_5683d20000','p9quartic238e_151d500_379d1250','p9steps238west_5683d20000_1847d6400','p9steps238west_1847d6400_291d1000')
def pmatrix(tab,weights,n):
    co=tab.tocoo();z=np.zeros(n*n,dtype=object);np.add.at(z,co.col,co.data.astype(object)*weights[co.row]);z=z.reshape(n,n)
    assert np.all(z==z.T)
    return z
def small_array(n):
    k=1<<(n-2)
    return np.column_stack((np.ones(k,dtype=np.int8),1-2*((np.arange(k)[:,None]>>np.arange(n-2))&1))).astype(np.int8)
def local(B,binary,initial):
    S=initial.copy();T=B.copy();np.fill_diagonal(T,0)
    for it in range(3*S.shape[1]):
        h=S[:,1:]@B[1:,0]
        if binary or B[0,0]<=0:S[:,0]=np.where(h>0,-1.,1.)
        else:S[:,0]=np.clip(-h/B[0,0],-1.,1.)
        gains=S[:,1:]*(S@T[:,1:])
        col=np.argmax(gains,axis=1);rows=np.flatnonzero(gains[np.arange(len(S)),col]>1e-14)
        if not len(rows):break
        S[rows,1+col[rows]]*=-1
    return S[:,1:]
def score(E,M,c,norm,s):
    a0,c0,f,k=c;scale=math.lcm(*(v.denominator for v in c));aa,cc,ff,kk=(int(v*scale) for v in c)
    K=ff*E+kk*M;C=aa*sum(E.ravel())+cc*sum(M.ravel())
    s=np.array([int(t) for t in s],dtype=object)
    A=int(K[0,0]);L=int(K[0,1:]@s);base=int(C+s@K[1:,1:]@s)
    q=F(-L,A) if A>0 and abs(L)<A else F(-1 if L>0 else 1)
    return F(base+A-2*abs(L),norm*scale), (base+A*q*q+2*L*q)/(norm*scale),q
def proxy(S,B):
    subs=S.astype(float);centre=np.einsum('ij,ij->i',subs@B[1:,1:],subs)
    L=subs@B[1:,0];A=B[0,0]
    binval=centre+A-2*np.abs(L)
    if A<=0:frac=binval
    else:
        z=np.clip(-L/A,-1,1);frac=centre+2*L*z+A*z*z
    return binval,frac
def go():
    st={};start=monotonic()
    for tag in SNAPS:
        p=ROOT/(tag+'_primal.npz');raw=p.read_bytes();sg=hashlib.sha256(raw).hexdigest();save=HERE/('frc6_'+sg[:18]+'.npz')
        if not save.exists():save.write_bytes(raw)
        assert sha(save)==sg
        x=np.load(BytesIO(raw))['primal'];weights=[max(F(0),F.from_float(float(z))) for z in x]
        D=max(z.denominator for z in weights);w=np.asarray([int(z*D) for z in weights],dtype=object);total=int(sum(w));norm=40320*total
        l,h=[F(z.replace('d','/')) for z in tag.split('_')[-2:]]
        r={};cases=[];rng=np.random.default_rng(12806)
        for t,(e,m,flags) in enumerate(tables()):
            n=len(flags);E=pmatrix(e,w,n);M=pmatrix(m,w,n);mass=int(sum(M.ravel()));assert mass>0
            eflt=E.astype(float)/mass;mflt=M.astype(float)/mass
            origin=rng.choice([-1.,1.],size=(32,n));origin[0]=1
            enum=small_array(n) if n<=19 else None
            if enum is not None:
                ss=enum.astype(float)
                eS=np.einsum('ij,ij->i',ss@eflt[1:,1:],ss);mS=np.einsum('ij,ij->i',ss@mflt[1:,1:],ss)
                eL=ss@eflt[1:,0];mL=ss@mflt[1:,0]
            rr=[]
            for b in TARGETS:
                I=floor_at(b,l,h)
                for mode in MODES:
                    c=coef(mode,b,h,I);a,bb,f,k=map(float,c);B=f*eflt+k*mflt
                    if enum is not None:
                        A=B[0,0];L=f*eL+k*mL;centre=f*eS+k*mS;binv=centre+A-2*np.abs(L)
                        if A<=0:frac=binv
                        else:
                            z=np.clip(-L/A,-1,1);frac=centre+A*z*z+2*L*z
                        seeds=enum[np.unique([np.argmin(binv),np.argmin(frac)])]
                    else:
                        seeds=np.vstack([local(B,True,origin),local(B,False,origin)])
                        seeds=seeds*np.sign(seeds[:,[0]])
                        bv,fv=proxy(seeds,B);seeds=seeds[np.unique([np.argmin(bv),np.argmin(fv)])]
                    cand=[]
                    for v in seeds:
                        bp,fp,q=score(E,M,c,norm,v);cand.append((bp,fp,q,''.join('+' if t>0 else '-' for t in v)))
                    bestbin=min(z[0] for z in cand);winner=min(cand,key=lambda z:z[1])
                    if winner[2] not in [-1,1] and winner[1]<bestbin:
                        item=dict(t=t,n=n,b=b,I=I,mode=mode,binary_observed=bestbin,price=winner[1],q=winner[2],sg=winner[3],binary_exhaustive_search=enum is not None)
                        rr.append(item)
            cases.extend(rr)
        r=dict(tag=tag,l=l,h=h,snapshot=save.name,sha=sg,types=38,thresholds=TARGETS,modes=MODES,improvements=cases)
        st[tag]=r;emit('frc6_candidates.json',st)
        print(tag,len(cases),sum(z['price']<0 for z in cases),[(z['t'],z['mode'],float(z['price']),float(z['binary_observed'])) for z in sorted(cases,key=lambda z:z['price'])[:3]],round(monotonic()-start,1),flush=True)
if __name__=='__main__':
    aff = ctypes.c_void_p(-1)
    mask = ctypes.c_size_t()
    system = ctypes.c_size_t()
    assert ctypes.windll.kernel32.GetProcessAffinityMask(aff,ctypes.byref(mask),ctypes.byref(system))
    assert ctypes.windll.kernel32.SetProcessAffinityMask(aff,ctypes.c_size_t(mask.value & -mask.value))
    go()



