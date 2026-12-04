from partition_c3 import *
from fractions import Fraction as F
import warnings
warnings.filterwarnings("ignore",message=".*options")
def primitives(M,n,d):
    v=np.asarray(n,dtype=np.int64);assert max(abs(v))<=d<=1000
    z=v[:,None]*v[None,:];K,E,S=M[:3]
    Q=lambda a,b:np.einsum("...ij,ij->...",a,b,dtype=np.int64)
    es=E.sum(axis=(-2,-1),dtype=np.int64)
    return np.stack((4*d*d*K.sum(axis=(-2,-1),dtype=np.int64),2*d*d*es,d*d*es+Q(E,z),4*Q(K,z),
        2*d*np.einsum("...ij,i->...",E,v,dtype=np.int64),2*d*np.einsum("...ij,j->...",S,v,dtype=np.int64),
        2*Q(S,z),2*Q(M[3],z) if len(M)==4 else es*0))
def vector(M,co,v,d):
    den=math.lcm(*(x.denominator for x in co))
    row=np.array([int(x*den) for x in co],dtype=object)@primitives(M,v,d).astype(object)
    return row,4*d*d*den*arm.DEN
def optimize(m,co,rng):
    K,E,S=m[:3];co=np.asarray(co,float);n=len(K)
    base=co[0]*K.sum()+(co[1]/2+co[2]/4)*E.sum()
    lin=co[4]*E.sum(axis=1)/2+co[5]*S.sum(axis=0)/2
    J=(co[2]*E/4+co[3]*K+co[6]*S/2)
    if len(m)==4:J=J+co[7]*m[3]/2
    J=(J+J.T)/2
    if n<=12:
        starts=arm.sign_list(n);sc=base+starts@lin+np.sum((starts@J)*starts,axis=1);seeds=starts[np.argsort(sc)[:4]].copy();binary=float(min(sc))
    else:
        seeds=rng.choice((-1,1),(24,n));off=J.copy();np.fill_diagonal(off,0)
        for t in range(n*2):
            scaled=seeds*(lin+2*(seeds@off));idx=scaled.argmax(axis=1);w=np.flatnonzero(scaled[np.arange(len(seeds)),idx]>1e-14)
            if not len(w):break
            seeds[w,idx[w]]*=-1
        sc=base+seeds@lin+np.sum((seeds@J)*seeds,axis=1);seeds=seeds[np.argsort(sc)[:5]];binary=float(min(sc))
    seeds=np.vstack([seeds,np.zeros(n),rng.uniform(-1,1,(4,n))]).astype(float)
    for it in range(20):
        prev=seeds.copy()
        for j in rng.permutation(n):
            g=lin[j]+2*seeds@J[:,j]-2*seeds[:,j]*J[j,j]
            seeds[:,j]=np.clip(-g/(2*J[j,j]),-1,1) if J[j,j]>1e-14 else np.where(g<=0,1,-1)
        if abs(prev-seeds).max()<2e-6:break
    z=np.rint(seeds*100).astype(int);v=z/100;sc=base+v@lin+np.sum((v@J)*v,axis=1);i=int(sc.argmin())
    return float(sc[i]),binary,z[i].tolist()
def scan(tag,b,lo,hi):
    P=np.load(C/"ratchet"/(tag+"_primal.npz"))["primal"];pw=[F.from_float(float(v)) for v in P];assert min(pw)>=-F(1,10**7)
    pw=[max(F(0),v) for v in pw];total=sum(pw);pw=[v/total for v in pw];P=np.asarray(pw,float)
    rng=np.random.default_rng(128);z=[];coverage={}
    for (t,h),M in arm.tables().items():
        m=np.tensordot(M,P,axes=([1],[0]))/arm.DEN
        if m[0].sum()<1e-10:continue
        for ell in map(F,("1/28","1/14","1/8","1/4","1/2")):
            for a,k in arm.VERTS+[(0,0)]:
                co=bal.coeff_bal(b,ell,a,k,lo/2,hi/2) if t==5 else arm.coeff(t,b,ell,a,k,hi/2)
                if co is None:continue
                q,bs,v=optimize(m,co,rng)
                if q>=-1e-11 or not any(abs(x)<100 for x in v) or q>=bs-1e-10:continue
                num,den=vector(M,co,v,100);sl=sum(w*int(n) for n,w in zip(num,pw))/den
                assert abs(float(sl)-q)<1e-11
                z.append(dict(t=t,h=h,a=a,k=k,ell=ell,v=v,den=100,score=str(sl),binary=bs,gain=float(sl)-bs))
                coverage[t,h]=coverage.get((t,h),0)+1
    z.sort(key=lambda r:F(r["score"]));out=dict(b=b,l=lo,u=hi,primal=tag,rows=z,covered={str(k):v for k,v in coverage.items()})
    store("quota_"+tag+".json",out);print(tag,len(z),z[:1],flush=True)
if __name__=="__main__":scan(sys.argv[1],*(F(x) for x in sys.argv[2:]))

