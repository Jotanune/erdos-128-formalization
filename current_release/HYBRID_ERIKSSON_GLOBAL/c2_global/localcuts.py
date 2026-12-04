from common2 import *
def build():
    gm=graphs()[6][1];lut=np.full(32768,-1,dtype=np.int16);maps=[];inds=[];res=[]
    pairs=list(itertools.combinations(range(6),2))
    for h,A in enumerate(gm):
        key=sum(A[i][j]<<k for k,(i,j) in enumerate(pairs));lut[key]=h;pp=masks(A);mp=np.full(64,-1,dtype=np.int16);mp[pp]=np.arange(len(pp));maps.append(mp);inds.append(len(pp));res.append(np.zeros((410,len(pp)**2),dtype=np.int32))
    for a,B in enumerate(graphs()[8][1]):
        A=np.array(B,dtype=np.int32);p=P8[:,A[P8[6],P8[7]]==1];cd=sum((A[p[i],p[j]]<<k for k,(i,j) in enumerate(pairs)),np.zeros(p.shape[1],dtype=np.int32))
        hi=lut[cd];ss=[sum(A[p[j],p[i]]<<j for j in range(6)) for i in (6,7)]
        for h in np.unique(hi):
            if h<0:continue
            w=(hi==h);f,g=[maps[h][s[w]] for s in ss];assert min(f)>=0
            res[h][a]=np.bincount(f*inds[h]+g,minlength=inds[h]**2)
    with gzip.open(HERE/"localcut.pkl.gz","wb",compresslevel=2) as f:pickle.dump(res,f)
def table():
    with gzip.open(HERE/"localcut.pkl.gz","rb") as f:return pickle.load(f)
def scan(p,seed,nstart=8):
    raw=table();gr=loadp("gram.pkl.gz");ans=[];rng=np.random.default_rng(seed)
    for h,E in enumerate(raw):
        G=gr[6,h];tot=(G@np.ones(G.shape[1]));n=math.isqrt(E.shape[1]);M=(p@E).reshape(n,n);M=(M+M.T)/2
        diagon=np.diag(M).copy();np.fill_diagonal(M,0);solutions={}
        for k in range(nstart):
            v=rng.choice([-1,1],n);local=M@v
            for z in range(n*8):
                pick=np.argmax(v*local)
                if v[pick]*local[pick]<=1e-14:break
                local-=2*v[pick]*M[pick];v[pick]*=-1
            if v[0]<0:v=-v
            same=(v[:,None]==v[None,:]).ravel();blocked=E@same;ed0=E.sum(axis=1)
            key="".join("+" if x==1 else "-" for x in v)
            # E_mono + 0.15 P - 2/47 - .15*.151 >= 0
            # branch valid when global B09 antecedents hold.
            slack=(p@blocked/2+F(3,40)*(p@ed0)-(F(2,47)+F(3,20)*F(151,1000))*(p@tot))/40320
            if key not in solutions:solutions[key]=float(slack)
        for key,sl in sorted(solutions.items(),key=lambda z:z[1])[:2]:ans.append(dict(h=h,sign=key,sl=sl))
    return sorted(ans,key=lambda z:z["sl"])
def inspect():
    if not (HERE/"localcut.pkl.gz").exists():build()
    out={}
    for i,(name,p) in enumerate(primals()):
        rows=scan(p,i,32);out[name]=rows
        print(name,sum(q["sl"]<0 for q in rows),rows[0],flush=True)
    localout("cutpilot.json",out)
if __name__=="__main__":inspect()
