"""Integer proof that all discrete orthogonal product functionals have positive price on a fixed formal vector."""
from orthogonal_prices import *
def verify(path):
    start=time.monotonic();z=np.load(path)["primal"];p=[max(F(0),F.from_float(float(v))) for v in z]
    pden=math.lcm(*(x.denominator for x in p));pnum=[int(x*pden) for x in p];den=sum(pnum)*math.factorial(8)
    M=np.zeros((162,162),dtype=object)
    for k,m in zip(pnum,table()):
        nz=m.nonzero()
        M[nz]+=k*m[nz].astype(object)
    mass=F(int(M.sum()),den);Fscale=1<<27;Tscale=1<<35;B=F(2)
    Mscale=1<<45
    while math.ceil(mass*Mscale)*math.ceil(Fscale*B)>=2**62:Mscale//=2
    grid=np.array(M*Mscale//den,dtype=np.int64)
    assert grid.sum(dtype=np.int64)*int(1) < 2**59
    ef=F(1,2*Fscale);em=F(int((M!=0).sum()),Mscale)
    # true |f|<=B, rounded |f'|<=B+ef. q is the true root mass.
    # Matrix entry round-down error sums to em. First contraction is re-rounded with absolute error 1/Tscale.
    err=(2*B*ef+ef*ef)*mass+(B+ef)**2*em+162*(B+ef)/Tscale
    den1=(Fscale*Mscale)//Tscale;assert den1*Tscale==Fscale*Mscale
    args=list(product([F(1,14),F(1,8),F(1,4),F(1,2)],[F(-1),F(0),F(1)]))

    cache={};low=None;tested=0
    precomp=[]
    for l,a in args:
        c,C,m=physical(F(3,125),F(1243,10000),F(3197,20000),l,a)
        lookup={}
        for ed in (0,1):
            for x,y in product((-1,0,1),repeat=2):
                v=c+C*x*y+m*(x+y)/2+ed*(1+x*y+a*(x+y))/4
                assert abs(v)<=B
                lookup[ed,x,y]=round(Fscale*v)
        precomp.append(lookup)
    def features(v):
        if v not in cache:
            inds=[(e,x,y) for e in (0,1) for x in v for y in v]
            cache[v]=np.array([[tab[i] for i in inds] for tab in precomp],dtype=np.int64)
        return cache[v]
    # At most 4 features per signature pair (constant, x+y, xy, adjacency); exact table cache speeds repeated prices.
    for ext,pol in getpolicies():
        x=np.vstack([features(u) for u in pol[:2]]);y=np.vstack([features(u) for u in pol[2:]])
        assert int(abs(x).max())*int(grid.sum())<2**62
        middle=(x@grid)//den1
        assert int(abs(middle).sum(axis=1).max())*int(abs(y).max())<2**62
        pair=middle@y.T;tested+=pair.size;m=int(pair.min());low=m if low is None else min(low,m)
    lower=F(low,Fscale*Tscale)-err;assert lower>0
    out=dict(checked=tested,primal_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),rational_lower_bound=str(lower),display=float(lower),roundoff_budget=str(err),root_mass=str(mass),scales=list(map(str,(Fscale,Mscale,Tscale))),seconds=time.monotonic()-start)
    (D/("orth_"+path.stem+"_lower.json")).write_text(json.dumps(out,indent=2),encoding="utf-8")
    print(path.name,tested,float(lower),out["seconds"])
if __name__=="__main__":
    for p in (H/"c4_master"/"c4x240_primal.npz",H/"c2_global"/"ratchet"/"c3w240c_primal.npz"):verify(p)


