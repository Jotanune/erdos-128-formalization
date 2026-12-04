import os
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[v]='1'
from upt_matching_joint import *
def scan():
    src=json.loads((work/'upt_alpha_gate.json').read_bytes());ti=matchtype();n,tab=kernel(ti);ms=masks(TYPES[ti]);out={};b=F(239,10000);cap=F(93,250)
    names=['empty']+[x[2:] for x in prices(ti,b,cap) if x.startswith('L:')]
    area=[np.array([int(m in set(map(int,s.split('.')))) for m in ms],dtype=np.int64) if s!='empty' else np.zeros(n,dtype=np.int64) for s in names]
    pairs=[(i,j) for i,j in combinations(range(1,len(area)),2) if not (area[i]*area[j]).any()]
    per=2*n*n;edge=np.arange(2).reshape(2,1,1);ones=np.ones(n,dtype=np.int64)
    lift=lambda g:np.tile(g.ravel(),2)
    for tag,a0 in src.items():
        vv=np.load(work/a0['snapshot'])['primal'];p=[max(F(0),F.from_float(float(z))) for z in vv];D=math.lcm(*(v.denominator for v in p));num=np.array([int(v*D) for v in p],dtype=object);D=int(num.sum())
        M=np.zeros(per*per,dtype=float);xf=np.asarray([float(z/D) for z in num])
        for z,(ids,counts) in zip(xf,tab):M[ids]+=z*counts/40320
        M=M.reshape(per,per);r=[]
        for i,S in enumerate(area):
            N=1-S
            f=(edge/2-4*float(b))*np.outer(N,N);direct=(f.ravel()@M).reshape(2,n,n).sum(axis=0);base=direct.sum()
            for a,bidx in pairs:
                A,B=area[a],area[bidx]
                if (S*(A+B)).any():continue
                union=lambda v:all(m&k for m in ms[S==1] for k in ms[v==1])
                gamma=F(1) if i==0 else 1-2*cap;ell=A+B;base=ell@direct@ell
                ab=np.outer(A,B);g=float(gamma)
                linear=((edge*np.outer(N,A)).ravel()@M@lift(np.outer(B,ell))-(edge*np.outer(N,B)).ravel()@M@lift(np.outer(A,ell)))
                gain=(edge*ab).ravel()@M@lift(ab)
                for sg in (-1,1):r.append((base+sg*g*linear-g*g*gain,base,i,a,bidx,sg,gamma))
        def exact(arr):
            return F(sum(int(z)*sum(int(i)*int(j) for i,j in zip(ct,arr[ids])) for z,(ids,ct) in zip(num,tab)),D*40320)
        hits=[]
        for price,base,i,a,bidx,sg,g in sorted(r)[:8]:
            N=1-area[i];A=area[a];B=area[bidx];ab=np.outer(A,B);ell=A+B
            ff=(b.denominator*edge-8*b.numerator)*np.outer(N,N);base=exact(np.outer(ff.ravel(),lift(np.outer(ell,ell))).ravel())/(2*b.denominator)
            lin=exact((np.outer((edge*np.outer(N,A)).ravel(),lift(np.outer(B,ell)))-np.outer((edge*np.outer(N,B)).ravel(),lift(np.outer(A,ell)))).ravel())
            gain=exact(np.outer((edge*ab).ravel(),lift(ab)).ravel());bill=base+sg*g*lin-g*g*gain
            hits.append(dict(I=names[i],A=names[a],B=names[bidx],sign=sg,gamma=str(g),old=str(base),linear=str(lin),gain=str(gain),new=str(bill)))
        out[tag]=dict(snapshot=a0['snapshot'],tests=len(r),numerical_clean_hits=sum(q[0]<-1e-14<=q[1] for q in r),best=hits)
        print(tag,len(r),out[tag]['numerical_clean_hits'],float(F(hits[0]['new'])),float(F(hits[0]['old'])),flush=True)
    (work/'upt_transport_normalized.json').write_text(json.dumps(out,indent=2,default=int)+'\n','utf8')
if __name__=='__main__':scan()

