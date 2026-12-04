import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"): os.environ[opt]="3"
from frc6_search import pmatrix,score
from frc6_rows import *
from collections import Counter,defaultdict

def scaled_min(E,M,coeff,wtotal):
    D=math.lcm(*(x.denominator for x in coeff))
    a,c,f,k=(int(x*D) for x in coeff)
    K=f*E+k*M
    C=int(a*sum(E.flat)+c*sum(M.flat))
    n=len(K); maxk=int(max(abs(x) for x in K.flat))
    # Bound every integer sum in both signed-64-bit contractions.
    sc=1<<35
    assert n*n*sc<1<<51
    small=np.array([int(x)*sc//maxk for x in K.flat],dtype=np.int64).reshape(n,n)
    def spins(m,fix):
        d=m-int(fix); vals=1-2*((np.arange(1<<d)[:,None]>>np.arange(d))&1)
        if fix: vals=np.column_stack((np.ones(len(vals),dtype=np.int64),vals))
        return vals.astype(np.int64)
    nl=(n+1)//2
    L,R=spins(nl,True),spins(n-nl,False)
    la=np.einsum('ij,ij->i',L@small[:nl,:nl],L)
    ra=np.einsum('ij,ij->i',R@small[nl:,nl:],R)
    cross=2*(L@small[:nl,nl:])
    def blocks():
        for j in range(0,len(L),64):
            yield j,la[j:j+64,None]+ra[None,:]+cross[j:j+64]@R.T
    best=min(int(np.min(B)) for j,B in blocks())
    minimum=None; sign=None; nprom=0
    for j,B in blocks():
        jj,kk=np.where(B<=best+2*n*n)
        for ii,rr in zip(jj,kk):
            v=np.concatenate([L[j+ii],R[rr]]).astype(int).astype(object)
            ex=int(C+v@K@v)
            if minimum is None or ex<minimum:minimum=ex;sign=''.join('+' if s>0 else '-' for s in v)
            nprom+=1
    return dict(binary_min=str(F(minimum,D*40320*wtotal)),binary_policy=sign,classes=n,signs_checked=1<<(n-1),exact_finalists=nprom,scale=sc,integer_min=best)

def adj(code,n):
    g=[[0]*n for _ in range(n)]
    for k,(u,v) in enumerate(itertools.combinations(range(n),2)):g[u][v]=g[v][u]=(code>>k)&1
    return g
def pack(g,p):
    return sum(g[u][v]<<k for k,(u,v) in enumerate(itertools.combinations(p,2)))
def recount(types):
    data=get(H/'audit/bridge_tables.json');look=defaultdict(list)
    for t in types:
        G=adj(data['graph6_masks'][t],6)
        for p in itertools.permutations(range(6)):look[pack(G,p)].append((t,p))
    answer={t:[] for t in types}
    for ic,code in enumerate(data['graph8_masks']):
        g=adj(code,8);curr=defaultdict(Counter)
        for S in itertools.combinations(range(8),6):
            orders=look.get(pack(g,S),())
            if not orders:continue
            u,v=set(range(8)).difference(S);uadj=[g[u][s] for s in S];vadj=[g[v][s] for s in S]
            for t,p in orders:
                m=sum(1<<x for x,b in zip(p,uadj) if b);n=sum(1<<x for x,b in zip(p,vadj) if b)
                curr[t][m,n,g[u][v]]+=2
        for t in types:answer[t].append(curr[t])
    return answer
def independent(cache,t,q,signs,coeff):
    a,c,f,k=coeff;scale=math.lcm(*(x.denominator for x in coeff))
    a,c,f,k=(int(x*scale) for x in coeff)
    R=adj(get(H/'audit/bridge_tables.json')['graph6_masks'][t],6)
    flags=[m for m in range(64) if not any(R[i][j] and m&(1<<i) and m&(1<<j) for i in range(6) for j in range(i))]
    D=q.denominator
    policy=dict(zip(flags,[q.numerator]+[D if s=='+' else -D for s in signs]))
    den=40320*scale*D**2
    return [sum(count*((c+a*edge)*D**2+(k+f*edge)*policy[u]*policy[v]) for (u,v,edge),count in host.items()) for host in cache[t]],den

def frozen(src):
    p=HERE/src['snapshot'];assert sha(p)==src['sha']
    xs=np.load(p)['primal']; xx=[max(F(0),F.from_float(float(z))) for z in xs]
    den=max(z.denominator for z in xx)
    return np.array([int(z*den) for z in xx],dtype=object)
def main():
    data=get(HERE/'frc6_candidates.json');lookup={};batches=[]
    for src in data.values():
        hits=[q for q in src['improvements'] if F(q['price'])<0]
        for q in hits:
            budget=F(q['q']).limit_denominator(256);t=q['t'];sg=q['sg']
            label='FRC6_'+str(t)+'_'+q['mode']+'_'+str(budget).replace('/','d')+'_'+sg
            lookup[label]=(t,budget,sg);q['label']=label
        batches.append((src,hits))
    cache=recount({s[0] for s in lookup.values()})
    results={}; first={}
    for src,hits in batches:
        w=frozen(src);total=int(sum(w));l=F(src['l']);h=F(src['h'])
        out=[];exact={}
        for q in hits:
            b=F(q['b']);I=F(q['I']); mode=q['mode'];lab=q['label']; t,rate,sg=lookup[lab]
            co=coef(mode,b,h,I);nums,den=independent(cache,t,rate,sg,co)
            _,val,d2=row(lab,b,l,h,I)
            assert all(int(x)*den==y*d2 for x,y in zip(val,nums))
            price=F(sum(z*int(v) for z,v in zip(nums,w)),total*den)
            if price>=0:continue
            out.append(dict(label=lab,t=t,b=b,I=I,ell=mode,price=price,binary_observed=q['binary_observed'],classes=q['n'],denominator=den,
                     prices_sha=hashlib.sha256(json.dumps(nums,separators=(',',':')).encode()).hexdigest()))
        key=lambda r:(F(r['price']),r['label'])
        for b in sorted(set(r['b'] for r in out)):
            for mode in ('byprice','globalbin','small_safe'):
                subset=[r for r in out if r['b']==b and (mode=='byprice' or F(r['binary_observed'])>=0 and r['classes']<=(19 if mode=='small_safe' else 24))]
                if not subset:continue
                first[src['tag'],b,mode]=min(subset,key=key)
        results[src['tag']]=dict(hash=src['sha'],l=l,h=h,candidates=sorted(out,key=key))
    emit('frc6_portfolio.json',results)
    for (tag,b,mode),r in first.items():
        if mode=='byprice':continue
        if mode=='small_safe' and not (tag.startswith('p9steps238west_5683d') and b==F(119,5000)):continue
        src=data[tag];w=frozen(src);total=int(sum(w));t=r['t']
        E,M,flags=tables()[t];n=len(flags)
        proof=scaled_min(pmatrix(E,w,n),pmatrix(M,w,n),coef(r['ell'],b,F(src['h']),F(r['I'])),total)
        proof.update(label=r['label'],b=b,fractional=r['price'],snapshot=src['sha'])
        exact[tag+'_'+str(b)+'_'+mode]=proof
        print(tag,b,t,float(F(proof['binary_min'])),float(r['price']),flush=True)
    emit('frc6_binary_minima.json',exact)
    print(sum(len(s['candidates']) for s in results.values()),len(lookup))
if __name__=='__main__':main()
