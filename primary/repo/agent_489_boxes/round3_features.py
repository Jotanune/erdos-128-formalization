import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "3"
from round3_base import *
from math import factorial
from functools import lru_cache
import scipy.sparse as sp
perm=np.array(list(itertools.permutations(range(6))),int).T
pairs=list(itertools.combinations(range(6),2))
def ebits(adj):
    return sum(((adj[u]>>v)&1)<<i for i,(u,v) in enumerate(pairs))
def arrays(adj,col):
    A0=np.array([[(v>>i)&1 for i in range(6)] for v in adj],dtype=np.int16)
    X0=1-np.asarray(col,dtype=np.int16)
    return A0,X0, X0[perm],1-X0[perm],{(i,j):A0[perm[i],perm[j]] for i,j in pairs}
def en(E,i,j):return E[tuple(sorted((i,j)))]
def kernel(adj,col):
    a0,x0,X,Y,E=arrays(adj,col);K=.5-X
    u=lambda i,j:.5*X[i]*X[j]*en(E,i,j)
    J=lambda i,j:.5*Y[i]*Y[j]*en(E,i,j)
    f={}
    def put(n,v):f[n]=float(np.mean(v))
    # Moments of the normalized one-site constraints now integrated on the
    # same colored graph distribution; YdW and YW^2 are 3-vertex patterns.
    put("yWW",Y[0]*X[1]*X[2]*E[0,1]*E[0,2])
    put("ydW",Y[0]*Y[1]*X[2]*E[0,1]*E[0,2])
    put("xy",X[0]*Y[1]);put("xx",X[0]*X[1]);put("yy",Y[0]*Y[1])
    put("C26X",u(0,1)*Y[2]+K[2]*X[0]*Y[1]*E[0,1]+float(c)*K[0]*K[1]*K[2]-float(T)*Y[2])
    put("C26Y",J(0,1)*(Y[2]-2*K[2])+float(c)*K[0]*K[1]*K[2]-float(T)*Y[2])
    # Ordered triple root types retain the edge and both colors of its partners.
    for side in (0,1):
        for other in (0,1):
            for ed in (0,1):
                anchor=(X[0] if side==0 else Y[0])*(X[3] if other==0 else Y[3])*(E[0,3] if ed else 1-E[0,3])
                name=f"{side}{other}{ed}"
                put("floor"+name,anchor*(E[0,1]-4*float(T)))
                opp=Y[1] if side==0 else X[1]
                put("cross"+name,anchor*(opp*E[0,1]-2*float(T)))
                put("window"+name,anchor*(float(A)-E[0,1])*(E[0,2]-4*float(T)))
                # Simultaneously exchange the X-neighbours of root 0 and
                # the Y-neighbours of root 3. This compares two actual cuts.
                p1=X[1]*(1-E[0,1])+Y[1]*E[1,3]
                p2=X[2]*(1-E[0,2])+Y[2]*E[2,3]
                put("swap"+name,anchor*E[1,2]*((p1==p2).astype(int)-(X[1]==X[2]).astype(int))/2)
    for count in (1,2):
        for ed in ((0,1) if count==2 else (0,)):
            anchor=X[0] if count==1 else X[0]*X[1]*(E[0,1] if ed else 1-E[0,1])
            t=tuple(range(count,count+4));i,j,l,m=t
            def R(v):return Y[v]*(1-E[0,v]*(E[1,v] if count==2 else 1))
            cr=X[l]*R(m)*en(E,l,m)
            er=.5*R(l)*R(m)*en(E,l,m)
            h=R(l)*R(m)
            z=f"{count}_{ed}"
            put("rootx"+z,anchor*((u(i,j)-float(T))*h+K[i]*R(j)*cr+K[i]*K[j]*er))
            put("rooty"+z,anchor*((J(i,j)-float(T))*h-K[i]*R(j)*(J(l,m)+er)+K[i]*K[j]*er))
            # Centered C26 inside the residual of one or two references.
            put("altX"+z,anchor*((u(i,j)-float(T))*R(l)+K[i]*cr+float(c)*K[i]*K[j]*K[l]))
            put("altY"+z,anchor*((J(i,j)-float(T))*R(l)-K[i]*(J(l,m)+er)+float(c)*K[i]*K[j]*K[l]))
    cyc=Y[:5].prod(axis=0)*E[0,1]*E[1,2]*E[2,3]*E[3,4]*E[0,4]
    cover=sum(E[i,5] for i in range(5))
    put("C5Y",cyc);put("xC5Y",X[5]*cyc);put("C5cover",X[5]*cyc*cover)
    put("parity",X[5]*cyc*(2-cover))
    put("edgeXoverlap",Y[0]*Y[1]*X[2]*E[0,1]*E[0,2]*E[1,2])
    put("sharedX",Y[0]*Y[1]*X[2]*E[0,2]*E[1,2])
    return f
def marked(adj,col,umask,cache):
    _,_,X,Y,E=cache
    U=((umask>>perm)&1);R=Y-U;K=.5-X
    f={}
    def put(n,v):f[n]=float(np.mean(v))
    put("regime",U[0]-K[1]);put("U_mass",U[0])
    for name,d in (("U",U),("R",R)):
        sig=1 if name=="U" else -1
        for co,tag in ((X[2],"x"),(Y[2],"y")):
            for e in (0,1):
                anc=d[0]*co*(E[0,2] if e else 1-E[0,2])
                put("threshold"+name+tag+str(e),sig*anc*X[1]*(E[0,1]-.5))
    for group,B in (("R",R),("U",U)):
        for t in (0,.5,1):
            def values(v,s,h):
                den=Y[s]*B[h]
                buy=t*K[s]*B[h]+(1-t)*B[v]*K[s]*Y[h]
                return den, X[v]*den+Y[v]*buy,Y[v]*(den-buy)
            den0,a,b=values(0,2,3);den1,aa,bb=values(1,4,5)
            put(group+"X"+str(t),.5*E[0,1]*a*aa-float(T)*den0*den1)
            put(group+"Y"+str(t),.5*E[0,1]*b*bb-float(T)*den0*den1)
    def sat(v,z):return X[v]*R[z]+U[v]*R[z]+R[v]*(K[z]-U[z])
    p0,p1=sat(0,2),sat(1,3)
    put("satX",.5*E[0,1]*p0*p1-float(T)*R[2]*R[3])
    put("satY",.5*E[0,1]*(R[2]-p0)*(R[3]-p1)-float(T)*R[2]*R[3])
    return f
def build():
    d=load();graphs=d["graphs"];main=[];aux=[];owner=[];masks=[];codes={};permd={}
    for gid,(adj,col) in enumerate(graphs):
        v=arrays(adj,col);main.append(kernel(adj,col))
        A0,X0,X,Y,E=v
        edgecode=sum(E[i,j].astype(np.int32)<<k for k,(i,j) in enumerate(pairs))
        colcode=sum(X[i].astype(np.int32)<<i for i in range(6))
        code=(colcode<<15)+edgecode
        for idx in np.unique(code,return_index=True)[1]:
            codes[int(code[idx])]=gid;permd[int(code[idx])]=int(idx)
        autom=perm[:,code==code[0]]
        norm={}
        for mask in range(64):
            if any(mask>>i&1 and (X0[i] or (mask&adj[i])) for i in range(6)):continue
            orbit=sum(((mask>>autom[i])&1)<<i for i in range(6));rep=int(orbit.min())
            if rep not in norm:
                norm[rep]=len(aux);aux.append(marked(adj,col,rep,v));owner.append(gid);masks.append(rep)
            norm[mask]=norm[rep]
        if gid==0:look=[]
        look.append(norm)
    def pack(lst):return {k:np.array([v[k] for v in lst]) for k in lst[0]}
    data=dict(main=pack(main),aux=pack(aux),owner=np.array(owner),masks=masks,lookup=look,codes=codes,perm_index=permd)
    assert min(data["main"]["parity"])>=0 and max(data["main"]["edgeXoverlap"])==0
    with gzip.open(D/"round3_features.pkl.gz","wb",compresslevel=2) as f:pickle.dump(data,f,protocol=5)
    print("XY",len(main),"XY + independent mark",len(aux))
def feats():
    with gzip.open(D/"round3_features.pkl.gz","rb") as f:return pickle.load(f)
if __name__=="__main__":build()

