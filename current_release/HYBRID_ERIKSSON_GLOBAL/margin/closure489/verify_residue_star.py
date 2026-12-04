import os
for opt in ('MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','OMP_NUM_THREADS'): os.environ[opt]='1'
from residue_separation import *
from hashlib import sha256
def verify():
    data=json.loads((work/('residue_RC4_'+(sys.argv[1]+'_' if len(sys.argv)>1 else '')+'directions.json')).read_bytes())
    all_rows=sorted(set(r for d in data.values() for r in d));I=F(198749,5000000)
    cols={r:[] for r in all_rows};families={}
    for key in all_rows:
        _,k,mode,g,v=key.split('_');assert mode=='MC'
        families.setdefault(int(k),[]).append((key,np.array([1 if i=='+' else -1 for i in g]),np.array([int(i) for i in v.split('.')],dtype=np.int64)))
    roots=np.array(list(itertools.permutations(range(8),4)),dtype=np.int64)
    free=np.array([sorted(set(range(8))-set(r)) for r in roots])
    pairs=list(itertools.combinations(range(4),2));U=list(itertools.combinations(range(8),2));bits=np.array([1,2,4,8])
    graphcodes=json.loads((h/'audit/bridge_tables.json').read_bytes())['graph8_masks']
    assert len(graphcodes)==410
    for code in graphcodes:
        G=np.zeros((8,8),dtype=np.int64)
        for k,(u,v) in enumerate(U):G[u,v]=G[v,u]=(code>>k)&1
        for t,rr in families.items():
            T=TYPES[t];keep=np.ones(len(roots),dtype=bool)
            for u,v in pairs:keep&=G[roots[:,u],roots[:,v]]==T[u][v]
            r=roots[keep];f=free[keep]
            values=G[f[:,:,None],r[:,None,:]]@bits
            ms=masks(T);lookup=np.full(16,-1);lookup[ms]=np.arange(len(ms));flag=lookup[values]
            assert (flag>=0).all()
            for key,sg,w in rr:
                total=0;inside=0
                for a,b in pairs:
                    c,d=[j for j in range(4) if j not in (a,b)]
                    ww=w[flag[:,c]]*w[flag[:,d]]
                    total+=int(ww.sum())
                    inside+=int((ww*(sg[flag[:,a]]==sg[flag[:,b]])*G[f[:,a],f[:,b]]).sum())
                cols[key].append((2*inside-4*I*total)/40320/10**10)
    # Independent row-by-row equality against the signed histogram (even a zero-mass host is checked).
    for t,rr in families.items():
        H=sparse.load_npz(h/'global'/f'hist_4_{t}.npz').tocoo()
        den=math.lcm(4,I.denominator)
        for key,sg,w in rr:
            base=np.zeros((len(w),len(w)),dtype=np.int64)+int(-I*den)
            coef=np.stack((base,base+(den//4)*(1+np.outer(sg,sg)))).astype(object)[:,:,:,None,None]
            full=coef*np.outer(w,w).astype(object)[None,None,None,:,:]
            prices=np.zeros(410,dtype=object);np.add.at(prices,H.row,H.data.astype(object)*full.ravel()[H.col])
            assert cols[key]==[F(int(t),den*40320*10**10) for t in prices]
    ans={}
    reqs={}
    for tag,kk in data.items():
        target=json.loads((work/('residue_star_'+tag+'.json')).read_bytes());vv=np.load(work/target['snapshot'])['primal']
        q=[max(F(0),F.from_float(float(z))) for z in vv];s=sum(q);q=[a/s for a in q]
        vals={k:sum(a*b for a,b in zip(q,cols[k])) for k in kk}
        for z in target['exact']:
            t=z['root'];ms=masks(TYPES[t]);u,v=z['edge'];site=z['site'];g=((ms>>u)&1)-((ms>>v)&1);sig=(g==0)*(2*((ms>>site)&1)-1)
            labels=['RC4_'+str(t)+'_MC_'+''.join('+' if a==1 else '-' for a in sg)+'_'+'.'.join(map(str,z['v'])) for sg in (g+sig,g-sig)]
            assert (vals[labels[0]]+vals[labels[1]])/2==F(z['new']), (tag,F(z['new']), (vals[labels[0]]+vals[labels[1]])/2)
        ans[tag]={key:str(val) for key,val in vals.items()}
        reqs[tag]=sha256((work/target['snapshot']).read_bytes()).hexdigest()
    result=dict(rows=len(all_rows),coefficients_replayed=len(all_rows)*410,adversaries=reqs,exact_costs=ans)
    p=work/('residue_RC4_'+(sys.argv[1]+'_' if len(sys.argv)>1 else '')+'replay.json');p.write_text(json.dumps(result,indent=2)+'\n','utf8')
    print(len(all_rows),len(all_rows)*410,sha256(p.read_bytes()).hexdigest())
if __name__=='__main__':verify()




