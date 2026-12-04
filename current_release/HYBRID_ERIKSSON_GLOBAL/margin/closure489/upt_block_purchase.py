import os
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[v]='1'
from upt_matching_joint import *
def main():
    source=json.loads((work/'upt_alpha_gate.json').read_bytes());ti=matchtype();n,tab=kernel(ti);ms=masks(TYPES[ti]);out={}
    b=F(239,10000);cap=F(93,250);known=prices(ti,b,cap);names=[x[2:] for x in known if x.startswith('L:')]
    area=[np.array([int(m in set(map(int,s.split('.')))) for m in ms],dtype=np.int64) for s in names]
    # The empty independent root set is also eligible.
    names=['empty']+names;area=[np.zeros(n,dtype=np.int64)]+area
    per=2*n*n;edge=np.arange(2).reshape(2,1,1);pairs=[]
    for i,j in combinations(range(1,len(area)),2):
        a,bv=area[i],area[j]
        if (a*bv).any():continue
        # Both sets independent by construction; empty contact cannot give a discount.
        if not any((u&v)==0 for u in ms[a==1] for v in ms[bv==1]):continue
        pairs.append((i,j))
    for tag,a0 in source.items():
        vv=np.load(work/a0['snapshot'])['primal'];p=[max(F(0),F.from_float(float(z))) for z in vv];D=math.lcm(*(v.denominator for v in p));num=np.array([int(v*D) for v in p],dtype=object);D=int(num.sum())
        M=np.zeros(per*per,dtype=float);xf=np.asarray([float(z/D) for z in num])
        for z,(ids,counts) in zip(xf,tab):M[ids]+=z*counts/40320
        M=M.reshape(per,per);r=[]
        for i,S in enumerate(area):
            f=(edge/2-4*float(b))*np.outer(1-S,1-S);F0=(f.ravel()@M).reshape(2,n,n).sum(axis=0)
            for x,y in pairs:
                A,B=area[x],area[y]
                if (S*(A+B)).any():continue
                qb=np.outer(A,B)
                E_AB=(M@(edge*qb).ravel()).reshape(2,n,n).sum(axis=0)
                corr=float(qb.ravel()@E_AB.ravel());base=float(A@F0@A+B@F0@B)
                price=base-(1-2*float(cap))**2*corr
                # A higher power-free coefficient is allowed exactly when S plus either A or B is independent.
                union=lambda v:all(m&k for m in ms[S==1] for k in ms[v==1])
                # If S is small relative to both sides, a different row based on global capacity alpha is available.
                bonus=(f.ravel()@M).sum()-corr/float(cap)**2 if union(A) and union(B) else None
                r.append((price,base,i,x,y,corr,bonus))
        vals=sorted(r);genuine=[j for j in vals if j[0]<-1e-14 and j[1]>=0];unique=[j for j in vals if j[6] is not None and j[6]<-1e-14]
        def terms(i,x,y):
            S=area[i].astype(object);A=area[x].astype(object);B=area[y].astype(object)
            f=(b.denominator*edge.astype(object)-8*b.numerator)*np.outer(1-S,1-S)
            W=np.tile((np.outer(A,A)+np.outer(B,B)).ravel(),2);ab=np.outer(A,B);r=np.tile(ab.ravel(),2)
            v=np.outer(f.ravel(),W).ravel()
            C=np.outer(r,(edge*ab).ravel()).ravel()
            return v,2*b.denominator,C
        def exact(arr):
            return F(sum(int(z)*sum(int(i)*int(j) for i,j in zip(ct,arr[ids])) for z,(ids,ct) in zip(num,tab)),D*40320)
        hits=[]
        for _,old,i,x,y,z,_ in (genuine or vals)[:5]:
            v,d,C=terms(i,x,y);old=exact(v)/d;gain=(1-2*cap)**2*exact(C)
            hits.append(dict(I=names[i],A=names[x],B=names[y],new=str(old-gain),base=str(old),discount=str(gain)))
        out[tag]=dict(snapshot=a0['snapshot'],tests=len(r),clean_hits=len(genuine),bonus_hits=len(unique),examples=hits)
        print(tag,len(r),len(genuine),len(unique),[(float(F(j['new'])),float(F(j['base']))) for j in hits[:2]],flush=True)
    (work/'upt_block_purchase.json').write_text(json.dumps(out,indent=2)+'\n','utf8')
if __name__=='__main__':main()
