from common import *
from gram import indices
def build():
    cert=json.loads((EXT/"certificates"/"erdos128_n8_31_1250.json").read_bytes());g=graphs()
    lut={}
    for t,ti in ((1,0),(2,0),(2,1)):
        ta=g[t][1][ti];n=4;ell=4-t
        pairs=[(j,k) for k in range(t,4) for j in range(t)]+list(itertools.combinations(range(t,4),2));keys=erik.gen_tf_flags(4,t,ta)[0];mp={v:j for j,v in enumerate(keys)}
        arr=np.full(1<<len(pairs),-1,dtype=int)
        for mask in range(len(arr)):
            A=np.zeros((4,4),dtype=int);A[:t,:t]=ta
            for k,(i,j) in enumerate(pairs):A[i,j]=A[j,i]=mask>>k&1
            if (A@A*A).sum()==0:arr[mask]=mp[erik.canon_flag(4,t,A.tolist())]
        lut[t,ti]=(len(keys),arr)
    output={}
    for h,adj in enumerate(g[8][1]):
        A=np.array(adj,dtype=np.int32);E={(i,j):A[P8[i],P8[j]] for i,j in itertools.combinations(range(8),2)}
        root=lambda t:sum((E[i,j]<<k for k,(i,j) in enumerate(itertools.combinations(range(t),2))),np.zeros(40320,dtype=np.int32))
        att=lambda t,j:sum(E[i,j]<<i for i in range(t))
        def add(key,labels,dim,seq,ok):
            if key not in output:output[key]=np.zeros((410,dim,len(seq)),dtype=np.int32)
            ix=np.flatnonzero(ok);bins=labels[ix]
            for k,m in enumerate(seq):
                x=m[ix] if isinstance(m,np.ndarray) else np.full(len(ix),m)
                output[key][h,:,k]=np.bincount(bins,weights=x,minlength=dim)
        def twoflag(t,ti,sites):
            m=len(sites);bits=sum((att(t,s)<<j*t for j,s in enumerate(sites)))
            bits+=sum(E[a,b]<<(k+t*m) for k,(a,b) in enumerate(itertools.combinations(sites,2)))
            dim,arr=lut[t,ti];return arr[bits],dim
        def up(e,uu,uv,zu,zv):
            s1=1-2*zu;s2=1-2*zv;inside=e*uu*uv;outside=e*(1-uu)*(1-uv)
            return [inside,outside,e,1,s1,s1*s2,(outside-inside)*s1,e*s1*s2,e*s1]
        one=np.ones(40320,dtype=np.int32);zeros=one*0
        # Physical terms use an integer dyadic scale; store beta dependence separately.
        f,dim=twoflag(1,0,(5,6,7));uu=E[0,1];uv=E[0,2];e=E[1,2];zs=E[0,3];zt=E[0,4]
        add("k1",f,dim,[e*(uu*(1-uv)+(1-uu)*uv)*(1-zs)*(1-2*zt)*2+e*(1-uu)*(1-uv)*(1-2*zs)*(1-2*zt),8*(1-zs)*(1-zt)],one)
        pats=[None,None]+[att(2,k) for k in range(2,8)];e=E[2,3]
        for ti,lr in ((0,"ne"),(1,"edge")):
            ok=E[0,1]==ti;f,m=twoflag(2,ti,(4,5));fb,_=twoflag(2,ti,(6,7));q=pats[4]*(4-ti)+pats[5]
            used=(pats[2]>0)&(pats[3]>0) if ti==0 else (((pats[2]==1)&(pats[3]==2))|((pats[2]==2)&(pats[3]==1)))
            notinside=e*(1-used)
            add(lr+"base",f*m+fb,m*m,[notinside,8*one],ok)
            z0=pats[6];z1=pats[7];vz=(1-2*np.isin(z0,[1,3]))*(1-2*(z1==2));cost=notinside*vz
            add(lr+"sh",q,(4-ti)**2,[cost,8*(z0==0)*(z1==0)],ok)
            if ti==0:
                add("v6",f,m,[cost,8*(z0==0)*(z1==0)],ok)
                U=[(k>0).astype(np.int32) for k in pats[2:]]
                seq=up(e,U[0],U[1],U[4],U[5]);add("e2lin",f,m,seq,ok);add("e2sos",q,16,seq,ok)
                ss=[1-2*x for x in U[2:]];s2=ss[0]*ss[1];s4=s2*ss[2]*ss[3];iu=e*U[0]*U[1];ou=e*(1-U[0])*(1-U[1])
                add("quartic",zeros,1,[1,s2,s4,e,e*s2,e*s4,iu,ou,(ou-iu)*ss[0],e*ss[0]],ok)
        for t in (3,4):
            seed=root(t);rules=cert[f"rule{t}_specs"]
            for i,rs in enumerate(rules):
                ta=g[t][1][rs["ti"]];target=sum(ta[a][b]<<i for i,(a,b) in enumerate(itertools.combinations(range(t),2)))
                vv=masks(ta);U=[np.isin(att(t,j),rs["pats"]).astype(np.int32) for j in range(t,t+4)]
                labels=np.searchsorted(vv,att(t,7)) if t==3 else zeros;dim=len(vv) if t==3 else 1
                add(f"t{t}_{i}",labels,dim,up(E[t,t+1],*U),seed==target)
                if t==4 and i==0:
                    p=[att(4,j) for j in range(4,8)];qidx=np.searchsorted(vv,p[2])*9+np.searchsorted(vv,p[3])
                    e=E[4,5]*(1-U[0]*U[1])
                    add("v9",qidx,81,[e,8*one],seed==target)
                    for nm,L,R in (("v8a",[3,5],[10,12]),("v8b",[3,10],[5,12])):
                        term=e*(1-2*np.isin(p[2],L))*(1-2*np.isin(p[3],R))
                        add(nm,zeros,1,[term,8*(1-U[2])*(1-U[3])],seed==target)
        if h%100==0:print("raw physical",h,flush=True)
    savep("physical.pkl.gz",output)
if __name__=="__main__":build()

