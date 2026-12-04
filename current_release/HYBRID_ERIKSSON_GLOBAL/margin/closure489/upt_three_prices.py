import os
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[v]='1'
from upt_matching_joint import *
def main():
    src=json.loads((work/'upt_alpha_gate.json').read_bytes());ti=matchtype();n,tab=kernel(ti);ms=masks(TYPES[ti]);out={};b=F(239,10000);cap=F(93,250)
    known=prices(ti,b,cap);names=[x[2:] for x in known if x.startswith('L:')]
    area=np.asarray([[int(m in set(map(int,s.split('.')))) for m in ms] for s in names]);Mcap=cap.numerator-cap.denominator*area
    per=2*n*n;ones=np.ones(n,dtype=np.int64)
    for tag,a0 in src.items():
        vv=np.load(work/a0['snapshot'])['primal'];p=[max(F(0),F.from_float(float(z))) for z in vv];D=math.lcm(*(v.denominator for v in p));num=np.array([int(v*D) for v in p],dtype=object);D=int(num.sum())
        M=np.zeros(per*per,dtype=float);xf=np.asarray([float(z/D) for z in num])
        for z,(ids,counts) in zip(xf,tab):M[ids]+=z*counts/40320
        M=M.reshape(per,per);r=[]
        for key,(vec,den) in known.items():
            B=(vec@M/den).reshape(2,n,n).sum(axis=0);pair=Mcap@B@Mcap.T/(cap.denominator**2)
            single=Mcap@B.sum(axis=1)/cap.denominator
            for i,j in combinations(range(len(names)),2):r.append((pair[i,j],min(single[i],single[j]),key,i,j))
        def exact(arr):
            return F(sum(int(z)*sum(int(x)*int(j) for x,j in zip(ct,arr[ids])) for z,(ids,ct) in zip(num,tab)),D*40320)
        hits=[]
        for _,positive,key,i,j in sorted(r)[:10]:
            vec,den=known[key];f=Mcap[i].astype(object);g=Mcap[j].astype(object)
            def elem(v,u):return exact(np.outer(vec,np.tile(np.outer(v,u).ravel(),2)).ravel())/den
            v=elem(f,g)/cap.denominator**2;o1=elem(f,ones)/cap.denominator;o2=elem(g,ones)/cap.denominator
            hits.append(dict(primitive=key,A=names[i],B=names[j],old=[str(o1),str(o2)],price=str(v)))
        out[tag]=dict(snapshot=a0['snapshot'],tests=len(r),clean=sum(q[0]<-1e-14<=q[1] for q in r),best=hits)
        print(tag,len(r),out[tag]['clean'],[(z['primitive'],float(F(z['price']))) for z in hits[:1]])
    (work/'upt_three_prices.json').write_text(json.dumps(out,indent=2,default=int)+'\n','utf8')
if __name__=='__main__':main()
