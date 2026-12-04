from exchange import *
from rational_gate import exactvec
from hashlib import sha256
sys.path.insert(0,str(D.parent/"structural"))
from verify_structural import named,true_beta

def independent(graph,rule):
    rows,colors=graph
    i,s,t,p0,p1,tau=rule
    root=ROOTS[i];cs,ms=RULES[s];ct,mt=RULES[t]
    p=[F(p0),F(p1)];tau=F(tau)
    def mark(site,co,mask,a,b):
        if co!=2 and colors[site]!=co:return 0
        x=rows[a]>>site&1;y=rows[b]>>site&1
        return [x,y,x*y,x*(1-y),y*(1-x)][mask]
    tally=[0]*9
    for a,b in itertools.permutations(range(6),2):
        if (colors[a],colors[b],rows[a]>>b&1)!=root:continue
        remainder=[v for v in range(6) if v not in (a,b)]
        cS={v:mark(v,cs,ms,a,b) for v in remainder}
        cT={v:mark(v,ct,mt,a,b) for v in remainder}
        for u,v,h,j in itertools.permutations(remainder):
            edge=rows[u]>>v&1;tag=colors[u]+colors[v]
            tally[tag]+=1;tally[3+tag]+=edge
            tally[6+colors[v]]+=edge*(cS[h]*cT[u]-cT[h]*cS[u])
            tally[8]+=cS[h]*cT[j]*edge*cS[u]*cT[v]
    v=[p[0]**2,p[0]*p[1],p[1]**2]
    coeff=[-4*B*c for c in v]+[q/2 for q in v]+[tau*p[0],tau*p[1],-tau*tau]
    return sum(a*b for a,b in zip(coeff,tally))/720
def maximum(G,cap):
    n=len(G);N=sum(cap);best=-1;cuts=[]
    for mask in range(1<<(n-1)):
        col=[mask>>i&1 for i in range(n)]
        cost=sum(cap[i]*cap[j] for i,j in itertools.combinations(range(n),2) if G[i][j] and col[i]!=col[j])
        if cost<best:continue
        if cost>best:best=cost;cuts=[]
        if 2*sum(c*w for c,w in zip(col,cap))<N:col=[1-c for c in col]
        cuts.append(col)
    return cuts
def real():
    out={}
    for name,G in named().items():
        n=len(G);temp=[]
        for cap in ([1]*n,[9+((3*i+2)%5) for i in range(n)]):
            w=[F(k,sum(cap)) for k in cap];N=sum(cap);m=max(sum(w[j]*G[i][j] for j in range(n)) for i in range(n))
            mcap=max(M,m);beta=true_beta(G,cap);sl=[];err=0
            for colors in maximum(G,cap):
                y=sum(w[i] for i in range(n) if colors[i]);p=F(1,2)/y
                if p>=1:continue
                for a,b in itertools.permutations(range(n),2):
                    if colors[a] or not colors[b] or not G[a][b]:continue
                    S=[colors[i]*G[b][i] for i in range(n)];T=[colors[i]*G[a][i] for i in range(n)]
                    h=sum(w[q]*S[q] for q in range(n));d=sum(w[q]*T[q] for q in range(n))
                    assert h<=mcap/2 and d<=mcap
                    tau=min(p/mcap,(1-p)/(mcap/2))
                    f=[w[i]*(p*colors[i]+tau*(h*T[i]-d*S[i])) for i in range(n)]
                    assert all(0<=xi<=wi for xi,wi in zip(f,w)) and sum(f)==F(1,2)
                    energy=lambda f:sum(f[i]*f[j] for i,j in itertools.combinations(range(n),2) if G[i][j])
                    ef=energy(f);assert ef>=beta;sl.append(ef-beta)
                    v0=[p*w[i]*colors[i] for i in range(n)];lS=lT=c=0
                    for i,j in itertools.permutations(range(n),2):
                        if G[i][j]:
                            lS+=S[i]*w[i]*v0[j];lT+=T[i]*w[i]*v0[j];c+=S[i]*T[j]*w[i]*w[j]
                    delta=ef-(energy(v0)+tau*(h*lT-d*lS)-tau*tau*h*d*c);assert delta==0
            temp.append(dict(roots=len(sl),actual_max_degree=str(m),regional_cap_applies=m<=M,
                         minimum_slack=str(min(sl)) if sl else None,identity_error=err))
        out[name]=temp
    return out
def main():
    report=read(D/"exact_separation.json");base,ee=decks()
    with gzip.open(ARCH/"round3_base.pkl.gz","rb") as f:gs=pickle.load(f)["graphs"]
    for row in report.values():
        idx=ROOTS.index(tuple(row["root"]));s=RULES.index(tuple(row["donor"]));t=RULES.index(tuple(row["receiver"]))
        ru=(idx,s,t,*row["base"],row["tau"])
        vec,den=exactvec(base,ee,idx,s,t,list(map(F,row["base"])),F(row["tau"]))
        for col,g in enumerate(gs):assert independent(g,ru)==F(int(vec[col]),den)
    rec=dict(independent_coefficient_count=1031*len(report),residual=0,tests=real(),
             table_sha=sha256((D/"primitives.npz").read_bytes()).hexdigest())
    (D/"exchange_gate.json").write_text(json.dumps(rec,indent=2),encoding="utf-8")
    print("verified",1031*len(report),rec["tests"])
if __name__=="__main__":main()

