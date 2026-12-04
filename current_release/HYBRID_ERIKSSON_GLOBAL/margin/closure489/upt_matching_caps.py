import os
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[v]='1'
from upt_matching_joint import *
def main():
    source=json.loads((work/'upt_alpha_gate.json').read_bytes());ti=matchtype();n,tab=kernel(ti);ms=masks(TYPES[ti]);out={}
    b=F(239,10000);cap=F(93,250);known=prices(ti,b,cap);names=[x[2:] for x in known if x.startswith('L:')]
    fs=np.array([[float(cap)-float(v in set(map(int,s.split('.')))) for v in ms] for s in names]);fnames=len(names)
    ints=np.rint(fs*cap.denominator).astype(np.int64)
    for tag,a in source.items():
        vv=np.load(work/a['snapshot'])['primal'];p=[max(F(0),F.from_float(float(z))) for z in vv];D=math.lcm(*(v.denominator for v in p));num=np.array([int(v*D) for v in p],dtype=object);D=int(num.sum())
        per=2*n*n;M=np.zeros(per*per,dtype=float);xf=np.asarray([float(z/D) for z in num])
        for z,(ids,counts) in zip(xf,tab):M[ids]+=z*counts/40320
        M=M.reshape(2,n,n,2,n,n).sum(axis=(0,3));mi=M.sum(axis=1)
        singles=np.einsum('pi,ikl->pkl',fs,mi);products=np.einsum('pi,qj,ijkl->pqkl',fs,fs,M,optimize=True)
        cand=[]
        for i,j in combinations(range(fnames),2):
            B=products[i,j];l,v=np.linalg.eigh((B+B.T)/2)
            for lam,wgt in zip(l,v.T):
                if lam>=-3e-15:break
                if min(wgt@singles[i]@wgt,wgt@singles[j]@wgt)<0:continue
                q=np.rint(wgt*100000).astype(np.int64)
                if q[np.flatnonzero(q)[0]]<0:q=-q
                cand.append((lam,i,j,q))
        def actual(f,g,q):
            U=np.outer(f,g);V=np.outer(q,q);Q=np.outer(np.tile(U.ravel(),2),np.tile(V.ravel(),2))
            return F(sum(int(z)*sum(int(i)*int(j) for i,j in zip(ct,Q.ravel()[ids])) for z,(ids,ct) in zip(num,tab)),D*40320*10**10)
        accepted=[]
        for e,i,j,q in sorted(cand,key=lambda z:z[0])[:12]:
            # Exact integers, separately before multiplication to prevent int64 overflow on large caps.
            f=ints[i].astype(object);g=ints[j].astype(object);q=q.astype(object)
            a1=actual(f,g,q)/(cap.denominator**2)
            b1=actual(f,np.ones(n,dtype=object),q)/cap.denominator;b2=actual(g,np.ones(n,dtype=object),q)/cap.denominator
            if a1<0<=min(b1,b2):accepted.append(dict(left=names[i],right=names[j],vector=list(map(int,q)),new=str(a1),old=[str(b1),str(b2)]))
        out[tag]=dict(snapshot=a['snapshot'],names=fnames,eigen_pencils=math.comb(fnames,2),candidates=len(cand),accepted=accepted)
        print(tag,out[tag]['eigen_pencils'],len(cand),[(t['left'],t['right'],float(F(t['new']))) for t in accepted[:4]],flush=True)
    (work/'upt_matching_caps.json').write_text(json.dumps(out,indent=2)+'\n','utf8')
if __name__=='__main__':main()
