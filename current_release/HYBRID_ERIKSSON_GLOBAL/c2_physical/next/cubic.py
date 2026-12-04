"""Asymmetric cubic envelope of the two prices with five roots, exact endpoint witnesses."""
from balanced import *
from fractions import Fraction as Q
import functools
from collections import defaultdict
L0=F(1243,10000);H0=F(3197,20000)
def build_cube():
    """Unordered triple of tail signatures; array entries count all six tail assignments."""
    G=gen_tf_graphs_up_to(8);t=5;edges=list(itertools.combinations(range(t),2))
    seq=np.array([p+tuple(i for i in range(8) if i not in p) for p in itertools.permutations(range(8),t)],dtype=np.int16).T
    lookup={};cs={}
    for h,A in enumerate(G[t][1]):
        masks=[m for m in range(1<<t) if all(not(A[i][j] and m>>i&1 and m>>j&1) for i,j in edges)]
        n=len(masks);lut=np.zeros(32,dtype=np.int16);lut[masks]=range(n);tri=np.array(list(itertools.combinations_with_replacement(range(n),3)),dtype=np.int16).T
        tri_lut=np.zeros((n,n,n),dtype=np.int16);tri_lut[tuple(tri)]=range(tri.shape[1])
        lookup[sum(A[i][j]<<k for k,(i,j) in enumerate(edges))]=(h,lut,tri_lut)
        cs[h]=(tri,np.zeros((410,tri.shape[1]),dtype=np.int32))
    for ix,A in enumerate(G[8][1]):
        A=np.array(A,dtype=np.int16)
        lab=sum(A[seq[i],seq[j]]<<k for k,(i,j) in enumerate(edges))
        masks=[sum(A[seq[i],seq[j]]<<i for i in range(5)) for j in range(5,8)]
        for code in np.unique(lab):
            if code not in lookup:continue
            h,lut,tr=lookup[code];sel=lab==code;ix3=np.sort(np.array([lut[m[sel]] for m in masks]),axis=0)
            cs[h][1][ix]=6*np.bincount(tr[tuple(ix3)],minlength=cs[h][1].shape[1])
    with gzip.open(D/"cube5.pkl.gz","wb",compresslevel=2) as f:pickle.dump(cs,f)
@functools.lru_cache(None)
def cubetables():
    path=D/"cube5.pkl.gz"
    if not path.exists():build_cube()
    with gzip.open(path,"rb") as f:return pickle.load(f)
def ceiling(r,b,B,J,Dval):
    """Fraction upper bound for max_t [(r-4b-Dval*g)t-Bt²-J*g*t³], g in ±1, 0<=t<=1."""
    assert B>0 and B>=3*abs(J)
    def part(g):
        v=lambda t:(r-4*b-Dval*g)*t-B*t*t-J*g*t**3
        der=lambda t:r-4*b-Dval*g-2*B*t-3*J*g*t*t
        if der(0)<=0:return F(0)
        if der(1)>=0:return v(1)
        lo=F(0);hi=F(1)
        for _ in range(19):
            x=(lo+hi)/2
            if der(x)>0:lo=x
            else:hi=x
        x=(lo+hi)/2
        upper=max(v(x)+der(x)*(u-x) for u in (lo,hi))
        scale=10**12
        return F(math.ceil(upper*scale),scale)
    return max(part(1),part(-1))
@functools.lru_cache(None)
def coefs(b,ell,a,k,jfrac,L,H):
    C=(H-4*b)/(2*ell)-k*H
    BL=C+k*L;BH=C+k*H
    if min(BL,BH)<=0 or not L<H:return None
    J=jfrac*min(BL,BH)
    def data(r,B):
        v=-J*((r-4*b)/(2*B))**2
        Dv=F(round(v*10**9),10**9)
        return ceiling(r,b,B,J,Dv),Dv
    al,dl=data(L,BL);ah,dh=data(H,BH)
    A=(ah-al)/(H-L);d=(dh-dl)/(H-L)
    return [al-A*L-2*b,A,F(1),C-2*b,F(a),d-a,F(k),F(0),dl-d*L,J]
def defs(h,sg):
    sign=np.array([1 if v=="+" else -1 for v in sg])
    K=tables()[5,h];tri,mat=cubetables()[h]
    return np.vstack([primitives(K,sign),4*np.einsum("...ij,i->...",K[0],sign),4*(mat@np.prod(sign[tri],axis=0))])
def name0(h,ell,a,k,jfrac,sg):return f"CUB_{h}_{ell}_{a}_{k}_{jfrac}_{sg}"
def regenerate_cub(label,b,L=L0,H=H0):
    _,h,ell,a,k,jfrac,sg=label.split("_");h,a,k=map(int,(h,a,k));assert abs(a)<=1 and abs(a)+abs(1+k)<=2
    ell,jfrac=F(ell),F(jfrac);assert ell>0 and abs(jfrac)<=F(1,3) and L>=4*b and L<H and b>=0
    assert set(sg)<={"+","-"} and len(sg)==tables()[5,h].shape[-1]
    co=coefs(b,ell,a,k,jfrac,L,H);assert co is not None
    d=math.lcm(*(z.denominator for z in co));n=np.array([int(z*d) for z in co],dtype=object)@defs(h,sg).astype(object)
    return label,n,4*DEN*d
def scan(p,b,L=L0,H=H0,maxcount=45):
    # Gates the extra cubic using fixed cut signatures already discovered by either price oracle.
    cand=defaultdict(set)
    for path in D.glob("*_balanced.json"):
        for row in json.loads(path.read_bytes()):
            _,h,ell,a,k,sg=row["label"].split("_");cand[int(h),sg].add((int(a),int(k)))
    for path in D.glob("*_cuts.json"):
        for row in json.loads(path.read_bytes()):
            t,h,_,ell,a,k,sg=row["rule"]
            if t==5:cand[h,sg].add((a,k))
    for path in (GLOB/"ratchet").glob("c3*_dual.json"):
        for z in json.loads(path.read_bytes()):
            fam=z["family"]
            if fam.startswith("BAL_"):_,h,ell,a,k,sg=fam.split("_");cand[int(h),sg].add((int(a),int(k)))
    opp={}
    for (h,sg),ak in cand.items():
        moments=(defs(h,sg)@p)/(4*DEN)
        for a,k in ak|{(0,0)}:
            for ell in map(F,("1/28","1/20","1/14","1/10","1/8","1/6","1/4","1/3")):
                c0=coefs(b,ell,a,k,F(0),L,H)
                if c0 is None:continue
                base=np.dot(np.asarray(c0,dtype=float),moments)
                for jfrac in map(F,("-1/3","-1/8","1/8","1/3")):
                    co=coefs(b,ell,a,k,jfrac,L,H);v=np.dot(np.asarray(co,dtype=float),moments)
                    if v< -1e-10 and v<base-1e-10:opp[name0(h,ell,a,k,jfrac,sg)]=(v,base)
    return dict(sorted(opp.items(),key=lambda z:z[1][0])[:maxcount])
def separate_cub(p,b,L=L0,H=H0):
    for tag in scan(p,b,L,H):yield regenerate_cub(tag,b,L,H)
def main():
    name=sys.argv[1];b=F(sys.argv[2]);path=D/(name+"_primal.npz");path=path if path.exists() else GLOB/"ratchet"/(name+"_primal.npz");p=np.load(path)["primal"];start=time.monotonic()
    hits=scan(p,b);w=[F.from_float(float(z)) for z in p];den=math.lcm(*(x.denominator for x in w));u=np.array([int(z*den) for z in w],dtype=object)
    res=[]
    for n,(x,base) in hits.items():
        _,num,d=regenerate_cub(n,b)
        m=F(int(num@u),d*sum(u));assert abs(float(m)-x)<1e-12
        res.append(dict(label=n,margin=str(m),display=float(m),quadratic_same_cut_float=base))
    (D/(name+"_cubic.json")).write_text(json.dumps(res,indent=1),encoding="utf-8")
    print(len(res),res[:1],time.monotonic()-start)
if __name__=="__main__":main()


