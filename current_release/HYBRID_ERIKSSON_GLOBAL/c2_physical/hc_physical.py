from hc_columns import *
sys.path.insert(0,str(D.parent/"structural"))
from verify_structural import named,true_beta
from verify_zero_float import canon_graph
from collections import Counter
def price(c,cut,ed,b,hi,ell,n):
    # All edge measures and signed masses are given in units of 1/n^2 and 1/n.
    risk=hi/2-4*b
    return F(ed-cut,n*n)+(risk*ell/2-2*b)+(risk/(2*ell)-2*b)*F(c*c,n*n)
def graphgate(G,cap,ells):
    n=len(G);N=sum(cap);b=true_beta(G,cap)
    edges=sum(cap[i]*cap[j]*G[i][j] for i,j in itertools.combinations(range(n),2))
    rho=F(2*edges,N*N);hi=max(HI,rho);assert hi>=8*b
    ds=[sum(cap[j]*G[i][j] for j in range(n)) for i in range(n)]
    mass=[0]*(1<<(n-1));cross=mass[:];slacks=[];exact=[]
    # Enumerate unordered cuts, with the final vertex in one fixed shore.
    for mask in range(len(mass)):
        if mask:
            z=mask&-mask;i=z.bit_length()-1;pre=mask^z
            own=sum(cap[j]*G[i][j] for j in range(n-1) if pre>>j&1)
            mass[mask]=mass[pre]+cap[i];cross[mask]=cross[pre]+cap[i]*(ds[i]-2*own)
        s=abs(2*mass[mask]-N);cut=cross[mask]
        original=F(edges-cut,N*N)+F(s,N)*(rho/2-4*b)-2*b*(1+F(s*s,N*N));assert original>=0
        exact.append(original)
        for ell in ells:
            v=price(s,cut,edges,b,hi,ell,N);assert v>=original
            slacks.append(v)
    return dict(beta=str(b),rho=str(rho),cap=str(hi),in_target_density=rho<=HI,
              cuts=len(mass),physical_min_slack=str(min(exact)),row_min_slack=str(min(slacks)))

def marked_c7(Hs,rec):
    caps=[6,7,8,7,6,8,7];C=named()["C7"];N=sum(caps);bn=true_beta(C,caps)
    r=2*sum(caps[i]*caps[j]*C[i][j] for i,j in itertools.combinations(range(7),2))
    rho=F(r,N*N);hi=max(rho,HI);risk=hi/2-4*bn
    probs=[0]*410;sh={v:i for i,v in enumerate(Hs[8][0])};names=rec["names"].tolist();vmat=rec["values"].astype(object)
    def multi(s):return math.factorial(len(s))//math.prod(math.factorial(k) for k in Counter(s).values())
    def induced(s):return [[C[i][j] for j in s] for i in s]
    for seq in itertools.combinations_with_replacement(range(7),8):
        probs[sh[canon_graph(8,induced(seq))]]+=multi(seq)*math.prod(caps[j] for j in seq)
    assert sum(probs)==N**8
    counts=vmat.transpose(0,2,1)@np.array(probs,dtype=object)
    cand={}
    for ix,name in enumerate(names):
        _,h,ell,s=name.split("_");h=int(h);ell=F(ell)
        masks=[m for m in range(64) if all(not(Hs[6][1][h][i][j] and m>>i&1 and m>>j&1) for i,j in itertools.combinations(range(6),2))]
        cand.setdefault(h,[]).append((ix,ell,{m:1 if c=="+" else -1 for m,c in zip(masks,s)}))
    table={}
    for h in cand:
        for p in itertools.permutations(range(6)):
            cd=key(Hs[6][1][h],p);table.setdefault(cd,[]).append((h,tuple(p.index(k) for k in range(6))))
    direct=np.zeros((len(names),3),dtype=object)
    for seq in itertools.combinations_with_replacement(range(7),6):
        w=math.prod(caps[j] for j in seq)
        cd=key(C,seq);repeat=math.prod(math.factorial(x) for x in Counter(seq).values())
        for h,inv in table.get(cd,[]):
            roots=[seq[k] for k in inv];ms=[sum(C[j][u]<<i for i,u in enumerate(roots)) for j in range(7)]
            weight=F(w,repeat)
            for ix,ell,s in cand[h]:
                co=[s[m] for m in ms];ma=sum(y*x for y,x in zip(caps,co))
                mono=sum(caps[i]*caps[j]*C[i][j]*(co[i]==co[j]) for i,j in itertools.product(range(7),repeat=2))
                direct[ix]+=np.array([mono,N*N,ma*ma],dtype=object)*weight
    assert np.all(direct*40320==counts)
    rows=[]
    for h,cs in cand.items():
        for ix,ell,_ in cs:
            mono,q,ss=direct[ix]
            sl=(F(mono,2)+(risk*ell/2-2*bn)*q+(risk/(2*ell)-2*bn)*ss)/N**8
            assert sl>=0;rows.append((q,sl))
    return dict(caps=caps,beta=str(bn),rho=str(rho),root_events_positive=sum(q>0 for q,s in rows),rows=len(rows),
             exact_moments_compared=108,max_residual=0,minimum_nonvacuous_slack=str(min(s for q,s in rows if q)))
def main():
    start=time.monotonic();rec=np.load(D/"HC_integer_primitives.npz");ells=sorted({F(n.split("_")[2]) for n in rec["names"].tolist()})
    tests={}
    for name,G in named().items():
        tests[name]=[graphgate(G,c,ells) for c in ([1]*len(G),[9+(3*i+2)%5 for i in range(len(G))])]
        print(name,tests[name][0],flush=True)
    out=dict(ell=list(map(str,ells)),test_graphs=tests,extra_marked=marked_c7(gen_tf_graphs_up_to(8),rec),
             total_cuts=sum(s["cuts"] for t in tests.values() for s in t),seconds=time.monotonic()-start)
    (D/"HC_physical_receipt.json").write_text(json.dumps(out,indent=2),encoding="utf-8")
    print("gate",out["total_cuts"],out["extra_marked"],out["seconds"])
if __name__=="__main__":main()

