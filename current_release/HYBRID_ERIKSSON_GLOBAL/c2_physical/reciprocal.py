from exchange import *
from fractions import Fraction as F
def deck():
    with gzip.open(ARCH/"round3_base.pkl.gz","rb") as f:gs=pickle.load(f)["graphs"]
    chosen=[(i,r,s,t) for i in range(8) for r in (0,1,2) for s,t in ((0,1),(1,0),(3,4),(4,3))]
    # r=global or a single color. Roles may be swapped, so both directions are included.
    out=np.zeros((len(chosen),43,len(gs)),dtype=np.int16)
    for k,(g,col) in enumerate(gs):
        A=np.array([[(v>>i)&1 for i in range(6)] for v in g],dtype=np.int16)
        Y=np.array(col,dtype=np.int16)[P];X=1-Y
        edge=A[P[2],P[3]];M0=np.stack([X[2]*X[3],X[2]*Y[3]+Y[2]*X[3],Y[2]*Y[3]])
        base=np.concatenate([M0,M0*edge]);root=4*Y[0]+2*Y[1]+A[P[0],P[1]]
        a=A[P[0][None,:],P];b=A[P[1][None,:],P];ms=(a,b,a*b,a*(1-b),b*(1-a))
        for l,(i,land,s,t) in enumerate(chosen):
            keep=root==i
            if not keep.any():continue
            u=(X,Y,1)[land];S=ms[s]*u;T=ms[t]*u
            b0=np.stack([np.ones(720,dtype=np.int16),S[4],T[4],S[4]*S[5],S[4]*T[5],T[4]*T[5]])
            out[l,:36,k]=(base[:,keep]@b0[:,keep].T).ravel()
            lin=(S[4]*T[2]-T[4]*S[2])*edge
            l0=np.stack([np.ones(720,dtype=np.int16),S[5],T[5]])
            out[l,36:42,k]=(np.stack([lin*X[3],lin*Y[3]])[:,keep]@l0[:,keep].T).ravel()
            out[l,42,k]=(edge*S[4]*T[5]*S[2]*T[3])[keep].sum()
    np.savez_compressed(D/"reciprocal.npz",counts=out,chosen=np.array(chosen))
def planes(A,D,pmin,pmax):
    # Find upper affine planes of max(d/pmin, a/(1-pmax)) on the mass rectangle.
    # Four corner constraints; the two upper facets interpolate the values at three corners.
    top=max(D/pmin,A/(1-pmax));a0=A/(1-pmax);d0=D/pmin
    return [(F(0),a0/A,d0/D),(a0+d0-top,(top-d0)/A,(top-a0)/D)]
def coeff(p,l):
    c,a,d=l;L2=[c*c,2*c*a,2*c*d,a*a,2*a*d,d*d];x,y=p;z=[x*x,x*y,y*y]
    return np.array([a*b for a in [-4*B*v for v in z]+[v/2 for v in z] for b in L2]+[a*b for a in p for b in l]+[-1],dtype=object)
def recipes(box,g=False):
    data=np.load(D/"reciprocal.npz");cnt=data["counts"];ids=data["chosen"]
    for ix,(i,c,src,tgt) in enumerate(ids.tolist()):
        if g and (i not in (0,1) or c!=2):continue
        rt=ROOTS[i]
        for p in policies(box,g):
            sender=(min(p) if c==2 else p[c]);receiver=(max(p) if c==2 else p[c])
            if sender<=0 or receiver>=1:continue
            m=F(2,5) if g else M
            A=cap(c,src,rt,m,not g);H=cap(c,tgt,rt,m,not g)
            for l in planes(A,H,sender,receiver):
                tag=(ix,*map(str,p),*map(str,l));cs=coeff(p,l)
                yield tag,cs,cnt[ix]
def keyrow(tag):
    data=np.load(D/"reciprocal.npz")["counts"];ix,*v=tag;xx=list(map(F,v))
    cs=coeff(xx[:2],xx[2:]);den=math.lcm(*(F(z).denominator for z in cs))
    raw=np.array([int(z*den) for z in cs],dtype=object)@data[ix]
    return np.array([F(int(z),720*den) for z in raw],dtype=object)
def scan():
    res={};withdata=np.load(D/"reciprocal.npz");tab=withdata["counts"];chosen=withdata["chosen"]
    for key,b,p,g in loadcases():
        av=(tab@p)/720;rr=[]
        for tag,cs,_ in recipes(b,g):
            ix=tag[0];value=float(np.asarray(cs,dtype=float)@av[ix]);rr.append((value,tag,chosen[ix].tolist()))
        rr.sort()
        res[key]=dict(tested=len(rr),worst=rr[0],negative=sum(z[0]<-1e-10 for z in rr))
        print(key,res[key],flush=True)
    (D/"reciprocal_scan.json").write_text(json.dumps(res,indent=2),encoding="utf-8")
if __name__=="__main__":
    if not (D/"reciprocal.npz").exists():deck()
    scan()

