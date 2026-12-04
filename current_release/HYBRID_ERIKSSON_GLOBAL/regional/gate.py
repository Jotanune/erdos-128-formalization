from catalog import *
from real_graphs import graph,masks,energies,exact_half
from round3_features import feats
from tables import RULES
def hist(G,cap,X):
    n=len(cap);f=feats();q=np.array(list(itertools.combinations_with_replacement(range(n),6)))
    bits=sum(G[q[:,i],q[:,j]]<<k for k,(i,j) in enumerate(itertools.combinations(range(6),2)))
    code=bits+sum(X[q[:,j]]<<j for j in range(6))*(1<<15)
    ids=np.array([f["codes"][k] for k in code])
    w=np.array([720//math.prod(math.factorial(x) for x in Counter(v).values()) for v in q])*np.prod(cap[q],axis=1)
    p=np.zeros(1031,dtype=np.int64);np.add.at(p,ids,w)
    assert int(sum(p))==int(sum(cap))**6;return p
def direct(G,cap,X):
    mon,u,H,masks0=tables();n=len(cap);N=int(cap.sum());P=int(cap@G@cap);Y=1-X
    U=np.zeros(u.shape[:2],dtype=np.int64);Z=np.zeros(H.shape[:3],dtype=np.int64)
    for i,j in itertools.product(range(n),repeat=2):
        if G[i,j]:continue
        a,b=G[i],G[j];un=a|b
        test=[un,un*X,un*Y,X*a+Y*b,a*b,a*(1-b),(a*b)|(Y*a)]
        for idx,C in enumerate(test):
            s=N-2*int(cap@C);cu=cap*C;cd=cap-cu;rd=int(cd@G@cd);ru=int(cu@G@cu)
            U[4*idx+2*(1-X[i])+1-X[j]]+=cap[i]*cap[j]*np.array([N**4,s*N**3,s*s*N*N,rd*N*N,ru*N*N,s*(rd-ru)*N,s*s*P,s*N*P,P*N*N])
    for i,j,k,l in itertools.permutations(range(n),4):
        if not G[i,l]*G[j,k] or G[i,j]+G[i,k]+G[j,l]+G[k,l]:continue
        sig=3*(2-2*G[i]-G[l])+(2-2*G[j]-G[k])
        for h,m in enumerate(masks0):
            cls=np.where(np.isin(sig,m),2,Y);cc=np.array([cap*(cls==v) for v in range(3)]);masses=cc.sum(axis=1)
            raw=cc@G@cc.T;w=int(cap[i]*cap[j]*cap[k]*cap[l])
            for idx,(s,t) in enumerate(((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))):
                v=w*(1+(s!=t))*np.array([masses[s]*masses[t],raw[s,t]])
                Z[3*h,idx]+=v;Z[3*h+1+int(Y[i]),idx]+=v
    return U,Z
def main():
    rec={};mon,u,h,_=tables()
    for name in ("C5","Petersen","Wagner","C7","Grotzsch","Clebsch"):
        G=graph(name);n=len(G);rec[name]=[]
        for version in (0,1):
            cap=np.array([2+2*(idx%3==0)*version for idx in range(n)],dtype=np.int64)
            X=np.array([int((i+version)%3==0) for i in range(n)],dtype=np.int64)
            S=masks(n);en=energies(S,cap,G);beta=exact_half(cap,G,S,en,S@cap);N=int(sum(cap));x=F(int(X@cap),N);rho=F(int(cap@G@cap),N*N)
            p=hist(G,cap,X);U,Z=direct(G,cap,X)
            assert np.array_equal(u.astype(np.int64)@p,720*U) and np.array_equal(h.astype(np.int64)@p,720*Z)
            means=expected(p,N**6)
            for (t,k) in mon:assert means[f"m{t}_{k}"]==[x**k*a for a in means[f"m{t}_0"]]
            rows=catalog(((x,x),),"E",rho,beta)
            mn=min(min(values(v,means)) for v in rows.values());assert mn>=0
            rec[name].append(dict(weights=cap.tolist(),rho=rho,x=x,beta=beta,coeff_residual=0,min_slack=mn))
        print(name,flush=True)
    save("gate.json",rec)
if __name__=="__main__":main()

