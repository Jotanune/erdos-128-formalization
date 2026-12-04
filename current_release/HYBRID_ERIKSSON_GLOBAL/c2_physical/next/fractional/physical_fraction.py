from audit_fraction import *
sys.path.insert(0,str(H/"structural"))
from verify_structural import named,true_beta
def sitegate(G,cap,z,ref):
    n=len(G);N=sum(cap);b=true_beta(G,cap);L=F(1243,10000);H0=F(3197,20000)
    E=[(i,j) for i,j in itertools.combinations(range(n),2) if G[i][j]]
    en=lambda u:sum(u[i]*u[j] for i,j in E)
    P=F(en(cap),N*N);L=min(P,L);H0=max(P,H0)
    if "j" in z:
        sys.path.insert(0,str(D.parent));import cubic
        co=cubic.coefs(b,F(z["ell"]),z["a"],z["k"],F(z["j"]),L,H0)
    else:co=coeff_bal(b,F(z["ell"]),z["a"],z["k"],L,H0)
    vs=z["v"];scale=z["den"];sg=dict(zip(masklist(ref),vs));t=len(ref); maps=rootmaps(ref)
    patterns={};root_count=0;den=2*scale*N;largest=0
    def check(v):
        nu=[cap[j]*(scale+v[j]) for j in range(n)];nd=[cap[j]*(scale-v[j]) for j in range(n)]
        s=F(sum(nu)-sum(nd),den)
        eu=F(en(nu),den**2);ed=F(en(nd),den**2)
        assert all(x+y==2*cap[j]*scale for j,(x,y) in enumerate(zip(nu,nd)))
        # Actual physical halves independent of the two algebraic numerators.
        plus,minus=(nu,nd) if s>=0 else (nd,nu)
        mass=sum(plus);assert mass>0
        prop=[F(y,2*mass) for y in plus];com=[F(x,N)-y for x,y in zip(cap,prop)]
        assert sum(prop)==sum(com)==F(1,2) and min(com)>=0
        h=z["a"]+z["k"]*s
        first=eu+ed+(P-4*b)*abs(s)-2*b*(1+s*s)+h*(eu-ed-s*P)
        poly=sum(x*y for x,y in zip(co,(1,P,eu+ed,s*s,eu-ed,s*P,s*(eu-ed),0,s,s**3)))
        assert en(prop)>=b and en(com)>=b and poly>=first>=0
        return [first,poly,en(prop)-b,en(com)-b]
    # Marked roots sampled with replacement; repeated sites may form the labelled type.
    for S in itertools.combinations_with_replacement(range(n),t):
        unique=set(tuple(S[j] for j in p) for p in maps.get(key(G,S),()))
        for R in unique:
            root_count+=1
            q=tuple(sg[sum(G[x][v]<<i for i,v in enumerate(R))] for x in range(n))
            if q not in patterns:patterns[q]=check(q)
    # An explicit policy using the interior fraction, even on graphs where the root never occurs.
    test=tuple(vs[(7*i+4)%len(vs)] for i in range(n))
    art=check(test)
    return dict(beta=str(b),P=str(P),energy_interval=[str(L),str(H0)],ordered_roots=root_count,policies=len(patterns),nonintegral_policies=sum(any(abs(s)<scale for s in v) for v in patterns),
                marked_minima=list(map(str,map(min,zip(*patterns.values())))) if patterns else None,control_policy_minima=list(map(str,art)))
def main():
    start=time.monotonic();_,z=first();ref=gen_tf_graphs_up_to(5)[5][1][z["h"]]
    label="fractional_physical"
    if "--cubic" in sys.argv:
        z=json.loads((D/"fractional_cubic_matching.json").read_bytes())["examples"][0];z=dict(z,v=z["sign"],den=100);ref=gen_tf_graphs_up_to(5)[5][1][z["h"]];label="fractional_cubic_physical"
    result={name:[sitegate(G,u,z,ref) for u in ([1]*len(G),[9+(3*i+2)%5 for i in range(len(G))])] for name,G in named().items()}
    report=dict(method="Real graph beta by all vertices of half polytope; each valid ordered root with replacement, direct costs of both physical halves and their BAL majorant.",root_events=sum(z["ordered_roots"] for zz in result.values() for z in zz),fractional_policies=sum(z["nonintegral_policies"] for zz in result.values() for z in zz),cases=result,seconds=time.monotonic()-start)
    (D/(label+".json")).write_text(json.dumps(report,indent=2),encoding="utf-8")
    print(report["root_events"],report["fractional_policies"],report["seconds"])
if __name__=="__main__":main()


