import os
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[v]='1'
from cap_pair_rows import *
from hashlib import sha256
from itertools import permutations,combinations
def check():
    bank=json.loads((HERE/'cap_pair_directions.json').read_bytes());keys=sorted({r['family'] for tag in bank.values() for r in tag['rows']})
    R=np.array(list(permutations(range(8),4)),dtype=np.int64)
    F0=np.array([sorted(set(range(8))-set(r)) for r in R]);TYPES=gen_tf_graphs_up_to(4)[4][1];q=F(93,250);groups={}
    for key in keys:
        ti,m,aa,bb,v,H=values(key,q);groups.setdefault(ti,[]).append((key,np.array(aa,dtype=np.int64),np.array(bb,dtype=np.int64),np.array(v)))
    ans={k:[] for k in keys};codes=json.loads((HYBRID/'audit/bridge_tables.json').read_bytes())['graph8_masks']
    # Preserve separate ordered assignments of the two capacity factors. Summing over unordered pairs would double cross terms unless symmetrized.
    for z in codes:
        G=np.zeros((8,8),dtype=np.int64)
        for k,(i,j) in enumerate(combinations(range(8),2)):G[i,j]=G[j,i]=z>>k&1
        for ti,rr in groups.items():
            T=TYPES[ti];ms=recipe(ti)[0];keep=np.ones(len(R),dtype=bool)
            for i,j in combinations(range(4),2):keep&=G[R[:,i],R[:,j]]==T[i][j]
            r=R[keep];f=F0[keep];sig=G[f[:,:,None],r[:,None,:]]@np.array([1,2,4,8]);lut=np.full(16,-1);lut[list(ms)]=np.arange(len(ms));flag=lut[sig]
            assert (flag>=0).all()
            for key,aa,bb,vv in rr:
                total=0
                for i,j in permutations(range(4),2):
                    x,y=sorted(set(range(4))-{i,j})
                    # Split cost from the large weights before summation; each term safely fits int64.
                    # Sum via Python integers to remain correct under any permitted vector.
                    part=(aa[flag[:,i]]*bb[flag[:,j]])*(vv[flag[:,x]]*vv[flag[:,y]])
                    total+=2*sum(map(int,part))
                ans[key].append(total)
    for k in keys:
        _,a,d=row(k,q);assert all(int(x)==y for x,y in zip(a,ans[k]))
    results={'scope':'all 410 hosts per exported key at cap 93/250','keys':len(keys),'coefficients':410*len(keys),'source_sha256':sha256((HERE/'cap_pair_directions.json').read_bytes()).hexdigest()}
    (HERE/'cap_pair_replay.json').write_text(json.dumps(results,indent=2)+'\n','utf8');print(results)
if __name__=='__main__':check()
