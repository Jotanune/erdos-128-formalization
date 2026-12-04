import os
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[v]='1'
from upt_matching_joint import *
def main():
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
        def parts(i,a,bidx,exact=False):
            S=area[i];A=area[a];B=area[bidx];ab=np.outer(A,B);ss=1-2*S;N=1-S
            edgepair=lambda u,v:(edge*np.outer(u,v)).ravel()
            mass=lambda u,v:lift(np.outer(u,v))
            if not exact:
                def hm(u,v):return u@M@v
            else:
                def hm(u,v):
                    mat=np.outer(u,v).ravel()
                    return F(sum(int(z)*sum(int(x)*int(j) for x,j in zip(ct,mat[idx])) for z,(idx,ct) in zip(num,tab)),D*40320)
            base=hm(edgepair(ones,ones),mass(ss,ss))/2+hm(edgepair(ones,S),mass(ss,ones))-4*(b if exact else float(b))*hm(mass(N,N),mass(ones,ones))
            lin=hm(edgepair(ones,A),mass(ss,B))-hm(edgepair(ones,B),mass(ss,A))+hm(edgepair(S,A),mass(B,ones))-hm(edgepair(S,B),mass(A,ones))
            gain=hm(edgepair(A,B),mass(A,B));return base,lin,gain
        for i,S in enumerate(area):
            N=1-S
            for a,bidx in pairs:
                A,B=area[a],area[bidx]
                if (S*(A+B)).any():continue
                union=lambda v:all(m&k for m in ms[S==1] for k in ms[v==1])
                gamma=1/cap if union(A) and union(B) else (1-2*cap)/cap
                base,lin,gain=parts(i,a,bidx)
                for sg in (-1,1):r.append((base+sg*float(gamma)*lin-float(gamma)**2*gain,base,i,a,bidx,sg,gamma))
        hits=[]
        for price,_,i,a,bidx,sg,g in sorted(r)[:6]:
            base,lin,gain=parts(i,a,bidx,True);val=base+sg*g*lin-g*g*gain
            hits.append(dict(I=names[i],A=names[a],B=names[bidx],sign=sg,gamma=str(g),base=str(base),new=str(val),linear=str(lin),gain=str(gain)))
        out[tag]=dict(snapshot=a0['snapshot'],tests=len(r),clean=sum(q[0]<-1e-14<=q[1] for q in r),best=hits)
        print(tag,len(r),out[tag]['clean'],float(F(hits[0]['new'])),float(F(hits[0]['base'])),flush=True)
    (work/'upt_companion.json').write_text(json.dumps(out,indent=2,default=int)+'\n','utf8')
if __name__=='__main__':main()
