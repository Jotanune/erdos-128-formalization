import os
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[v]='1'
from upt_matching_joint import *
def main():
    src=json.loads((work/'upt_alpha_gate.json').read_bytes());ti=matchtype();n,tab=kernel(ti);ms=masks(TYPES[ti]);out={};b=F(239,10000);cap=F(93,250)
    known=prices(ti,b,cap);names=['empty']+[x[2:] for x in known if x.startswith('L:')]
    area=[np.array([int(m in set(map(int,s.split('.')))) for m in ms],dtype=np.int64) if s!='empty' else np.zeros(n,dtype=np.int64) for s in names]
    pairs=[(i,j) for i,j in combinations(range(1,len(area)),2) if not (area[i]*area[j]).any()]
    per=2*n*n;edge=np.arange(2).reshape(2,1,1);ones=np.ones(n,dtype=np.int64)
    lift=lambda g:np.tile(g.ravel(),2)
    for tag,a0 in src.items():
        vv=np.load(work/a0['snapshot'])['primal'];p=[max(F(0),F.from_float(float(z))) for z in vv];D=math.lcm(*(v.denominator for v in p));num=np.array([int(v*D) for v in p],dtype=object);D=int(num.sum())
        M=np.zeros(per*per,dtype=float);xf=np.asarray([float(z/D) for z in num])
        for z,(ids,counts) in zip(xf,tab):M[ids]+=z*counts/40320
        M=M.reshape(per,per);r=[];tested=0;worst=1
        for i,S in enumerate(area):
            N=1-S
            f=(edge/2-4*float(b))*np.outer(N,N);B0=(f.ravel()@M).reshape(2,n,n).sum(axis=0);base=B0.sum()
            for a,bidx in pairs:
                A,B=area[a],area[bidx]
                if (S*(A+B)).any():continue
                union=lambda v:all(m&k for m in ms[S==1] for k in ms[v==1])
                gamma=1/cap if union(A) and union(B) else (1-2*cap)/cap;g=float(gamma)
                ab=np.outer(A,B)
                V=(((edge*np.outer(N,A)).ravel()@M).reshape(2,n,n).sum(axis=0)*B[:,None]-((edge*np.outer(N,B)).ravel()@M).reshape(2,n,n).sum(axis=0)*A[:,None]).sum(axis=0)
                gain=(edge*ab).ravel()@M@lift(ab)
                C=np.empty((n+1,n+1));C[:-1,:-1]=(B0+B0.T)/2;C[-1,:-1]=C[:-1,-1]=g*V;C[-1,-1]=base-g*g*gain
                eig,W=np.linalg.eigh(C);tested+=1;worst=min(worst,eig[0])
                evals,vec=np.linalg.eigh(C[:-1,:-1])
                pos=vec[:,evals>1e-14]
                proj=np.zeros((n+1,len(pos.T)+1));proj[:-1,:-1]=pos;proj[-1,-1]=1.
                extra,Y=np.linalg.eigh(proj.T@C@proj)
                for e,z in sorted(list(zip(eig,W.T))+list(zip(extra,(proj@Y).T)),key=lambda item:item[0]):
                    if e>=-1e-14:break
                    q=z[:-1];mu=z[-1];old=q@B0@q+mu**2*base
                    if min(q@B0@q,base-g*g*gain,old)>=0:
                        v=np.rint(z*100000).astype(np.int64)
                        if v[np.flatnonzero(v)[0]]<0:v=-v
                        r.append((e,i,a,bidx,gamma,v))
        def exact(arr):
            return F(sum(int(z)*sum(int(x)*int(j) for x,j in zip(ct,arr[ids])) for z,(ids,ct) in zip(num,tab)),D*40320)
        hits=[]
        for _,i,a,bidx,g,v in sorted(r,key=lambda z:z[0])[:16]:
            N=1-area[i];A=area[a];B=area[bidx];ab=np.outer(A,B);wv=v[:-1];mu=int(v[-1])
            ff=(b.denominator*edge-8*b.numerator)*np.outer(N,N)
            base=exact(np.outer(ff.ravel(),lift(np.outer(wv,wv)+mu*mu)).ravel())/(2*b.denominator)
            lin=exact((np.outer((edge*np.outer(N,A)).ravel(),lift(np.outer(B,wv)))-np.outer((edge*np.outer(N,B)).ravel(),lift(np.outer(A,wv)))).ravel())
            gain=exact(np.outer((edge*ab).ravel(),lift(ab)).ravel())
            bill=(base+2*mu*g*lin-mu*mu*g*g*gain)/10**10
            if bill<0:hits.append(dict(I=names[i],A=names[a],B=names[bidx],gamma=str(g),vector=v.tolist(),base=str(base/10**10),new=str(bill)))
        out[tag]=dict(snapshot=a0['snapshot'],tests=tested,eligible=len(r),worst=float(worst),hits=hits)
        print(tag,tested,len(r),len(hits),worst,[(q['I'],q['A'],q['B'],float(F(q['new']))) for q in hits[:3]],flush=True)
    (work/'upt_transport_positive_pencil.json').write_text(json.dumps(out,indent=2,default=int)+'\n','utf8')
if __name__=='__main__':main()

