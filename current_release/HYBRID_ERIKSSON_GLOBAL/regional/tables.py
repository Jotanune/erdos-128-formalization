from common import *
from round3_features import load,arrays
from scipy import sparse
from itertools import combinations as choose
@lru_cache(None)
def canonical(n,colors,edges):
    pairs=list(choose(range(n),2));index={ab:i for i,ab in enumerate(pairs)}
    def key(p):
        c=sum(((colors>>v)&1)<<i for i,v in enumerate(p))
        a=sum(((edges>>index[tuple(sorted((p[i],p[j])))] )&1)<<idx for idx,(i,j) in enumerate(pairs))
        return c*(1<<len(pairs))+a
    return min(map(key,itertools.permutations(range(n))))
def color_monomials(graphs):
    data={}
    for t in range(6):
        tags={};items=[];denom=[math.comb(6,t)*math.comb(6-t,k) for k in range(7-t)]
        for colid,(adj,colors) in enumerate(graphs):
            x=[1-c for c in colors];sx=sum(x)
            for sel in choose(range(6),t):
                co=sum(x[v]<<i for i,v in enumerate(sel));ed=sum(((adj[sel[i]]>>sel[j])&1)<<u for u,(i,j) in enumerate(choose(range(t),2)))
                tag=canonical(t,co,ed);idx=tags.setdefault(tag,len(tags));rem=sx-co.bit_count()
                items.append((idx,colid,rem))
        arr=np.array(items).T
        for k,d in enumerate(denom):
            val=np.array([math.comb(i,k) if i>=k else 0 for i in range(7)])
            M=sparse.coo_matrix((val[arr[2]],(arr[0],arr[1])),shape=(len(tags),len(graphs))).tocsr()
            M.eliminate_zeros();data[(t,k)]=(M,d,list(tags))
    return data

RULES=("union","Xunion","Yunion","colorcross","common","difference","common_plus_Y0")
def moments(graphs):
    allu=np.empty((4*len(RULES),9,len(graphs)),np.int16)
    masks=[(0,1),(3,4),(0,3),(1,4),(0,1,3,4),(0,),(1,),(3,),(4,),(2,5,6,7,8),(8,),(2,5)]
    allh=np.zeros((len(masks)*3,6,2,len(graphs)),np.int16)
    for idx,(adj,col) in enumerate(graphs):
        _,_,X,Y,e=arrays(adj,col);rho=e[2,3]
        for rule_index,rule in enumerate(RULES):
            def U(i):
                a=e[0,i];b=e[1,i];u=a|b
                return dict(union=u,Xunion=X[i]*u,Yunion=Y[i]*u,colorcross=X[i]*a+Y[i]*b,common=a*b,difference=a*(1-b),common_plus_Y0=(a*b)|(Y[i]*a))[rule]
            u,v=U(2),U(3);s,t=1-2*U(4),1-2*U(5);ru=rho*u*v;rd=rho*(1-u)*(1-v)
            features=np.stack([np.ones_like(s),s,s*t,rd,ru,s*(rd-ru),s*t*rho,s*rho,rho])
            for ci,(c1,c2) in enumerate(itertools.product((X,Y),repeat=2)):
                keep=c1[0]*c2[1]*(1-e[0,1]);allu[4*rule_index+ci,:,idx]=features@keep.astype(np.int32)
        match=e[0,3]*e[1,2]*(1-e[0,1])*(1-e[0,2])*(1-e[1,3])*(1-e[2,3])
        # Digit 0/1/2 for first endpoint, second endpoint, neither; for the
        # first and second edge the table is a 3x3 matrix in row-major order.
        def sig(i):return 3*(2-2*e[0,i]-e[3,i])+(2-2*e[1,i]-e[2,i])
        s4,s5=sig(4),sig(5)
        for k,mask in enumerate(masks):
            c4=np.where(np.isin(s4,mask),2,Y[4]);c5=np.where(np.isin(s5,mask),2,Y[5])
            pair=3*np.minimum(c4,c5)+np.maximum(c4,c5)
            for n,code in enumerate((0,1,2,4,5,8)):
                for tail,en in enumerate((np.ones_like(match),e[4,5])):
                    val=match*(pair==code)*en
                    for j,cc in enumerate((np.ones_like(match),X[0],Y[0])):allh[3*k+j,n,tail,idx]=val@cc.astype(np.int32)
    return allu,allh,masks
def main():
    gs=load()["graphs"];mon=color_monomials(gs);u,h,m=moments(gs)
    with gzip.open(HERE/"tables.pkl.gz","wb") as file:pickle.dump((mon,u,h,m),file)
    save("tables.json",dict(types=len(gs),upt_rules=RULES,root_groups=u.shape[0],anchored_masks=m,signature_digits=["first endpoint","second endpoint","neither"],colored_subtypes={t:mon[t,0][0].shape[0] for t in range(6)},sha256=sha(HERE/"tables.pkl.gz")))
if __name__=="__main__":main()

