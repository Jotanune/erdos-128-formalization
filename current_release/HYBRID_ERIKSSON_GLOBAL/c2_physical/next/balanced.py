"""Common quadratic curvature at both density endpoints: separates five-root cuts with three free samples."""
from library import *
LO=F(1243,10000)
def coeff_bal(b,ell,a,k,L=LO,H=HI/2):
    if not (4*b<=L<H and ell>0 and abs(a)<=1 and abs(a)+abs(1+k)<=2):raise ValueError("outside certified domain")
    C=(H-4*b)/(2*ell)-k*H
    if C+k*L<=0:return None
    alp=(L-4*b)**2/(4*(C+k*L));bet=(H-4*b)**2/(4*(C+k*H))
    slope=(bet-alp)/(H-L);a0=alp-L*slope
    return list(map(F,[a0-2*b,slope,1,C-2*b,a,-a,k,0]))
def name0(h,ell,a,k,sg):return f"BAL_{h}_{ell}_{a}_{k}_{sg}"
def regenerate_bal(name,b,L=LO,H=HI/2):
    _,h,ell,a,k,sg=name.split("_");h,a,k=map(int,(h,a,k));ell=F(ell)
    co=coeff_bal(F(b),ell,a,k,L,H);assert co is not None
    V=tables()[5,h];v=np.array([1 if s=="+" else -1 for s in sg],dtype=int);assert set(sg)<={"+","-"} and len(v)==V.shape[-1]
    d=math.lcm(*(z.denominator for z in co))
    return name,np.array([int(z*d) for z in co],dtype=object)@primitives(V,v).astype(object),4*d*DEN
def spin_bal(M,co,rng):
    K,E,S=M;co=np.asarray(co,dtype=float);const=co[0]*K.sum()+(co[1]/2+co[2]/4)*E.sum()
    lin=co[4]*E.sum(axis=1)/2+co[5]*S.sum(axis=0)/2;J=co[2]*E/4+co[3]*K+co[6]*S/2
    J=(J+J.T)/2;const+=np.trace(J);np.fill_diagonal(J,0);n=len(lin)
    if n<=16:gs=sign_list(n)
    else:
        gs=rng.choice([-1,1],(96,n));gs[0]=1;gs[1]=-1
        for _ in range(2*n):
            gain=gs*(2*(gs@J)+lin);idx=gain.argmax(axis=1);sel=np.where(gain[np.arange(len(gs)),idx]>1e-14)[0]
            if not len(sel):break
            gs[sel,idx[sel]]*=-1
    vals=const+gs@lin+np.sum((gs@J)*gs,axis=1);ix=int(np.argmin(vals));return vals[ix],gs[ix]
def proposals(p,b,seed=12,L=LO,H=HI/2):
    rng=np.random.default_rng(seed);hit={}
    for (t,h),V in tables().items():
        if t!=5:continue
        obs=np.tensordot(V,p,axes=([1],[0]))/DEN
        if obs[0].sum()<1e-12:continue
        for ell in map(F,("1/28","1/20","1/14","1/10","1/8","1/6","1/4","1/3","1/2")):
            for a,k in VERTS+[(0,0)]:
                co=coeff_bal(b,ell,a,k,L,H)
                if co is None:continue
                val,sg=spin_bal(obs,co,rng)
                if val< -1e-11:hit[name0(h,ell,a,k,"".join("+" if x==1 else "-" for x in sg))]=float(val)
    return hit
def separate_bal(p,b,max_count=85,seed=12,L=LO,H=HI/2):
    hit=proposals(np.asarray(p,dtype=float),b,seed,L,H)
    for name in sorted(hit,key=hit.get)[:max_count]:yield regenerate_bal(name,b,L,H)
def bank_bal(b,L=LO,H=HI/2):
    tags=set()
    for path in D.glob("*_balanced.json"):
        for r in json.loads(path.read_bytes()):tags.add(r["label"])
    for k in sorted(tags):yield regenerate_bal(k,b,L,H)
def main():
    for name,p in targets():
        ws=[F.from_float(float(z)) for z in p];den=math.lcm(*(x.denominator for x in ws));w=np.array([int(x*den) for x in ws],dtype=object)
        for b in (F(61,2500),F(243,10000)):
            hit=proposals(p,b);out=[]
            for tag,v in sorted(hit.items(),key=lambda z:z[1]):
                _,num,d=regenerate_bal(tag,b)
                ex=F(int(num.astype(object)@w),d*sum(w));assert abs(float(ex)-v)<2e-12
                out.append(dict(label=tag,margin=str(ex),display=float(ex)))
            (D/(name+"_"+str(b.numerator)+"_"+str(b.denominator)+"_balanced.json")).write_text(json.dumps(out,indent=1),encoding="utf-8")
            print(name,b,len(out),out[:1],flush=True)
if __name__=="__main__":main()


