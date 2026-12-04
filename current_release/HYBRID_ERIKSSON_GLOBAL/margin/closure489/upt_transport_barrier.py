import os
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[v]='1'
from upt_matching_joint import *
from hashlib import sha256
def main():
    src=json.loads((work/'upt_alpha_gate.json').read_bytes());ti=matchtype();n,tab=kernel(ti);ms=masks(TYPES[ti]);out={};b=F(239,10000);cap=F(93,250)
    known=prices(ti,b,cap);names=['empty']+[x[2:] for x in known if x.startswith('L:')]
    area=[np.array([int(m in set(map(int,s.split('.')))) for m in ms],dtype=np.int64) if s!='empty' else np.zeros(n,dtype=np.int64) for s in names]
    pairs=[(i,j) for i,j in combinations(range(1,len(area)),2) if not (area[i]*area[j]).any()]
    per=2*n*n;edge=np.arange(2).reshape(2,1,1);ones=np.ones(n,dtype=np.int64)
    xkey=lambda v:v.tobytes()
    for tag,a0 in src.items():
        vv=np.load(work/a0['snapshot'])['primal'];p=[max(F(0),F.from_float(float(z))) for z in vv];D=math.lcm(*(v.denominator for v in p));num=[int(v*D) for v in p];den=40320*sum(num)
        M=np.zeros(per*per,dtype=object)
        for z,(ids,counts) in zip(num,tab):M[ids]+=z*counts.astype(object)
        M=M.reshape(per,per);assert np.array_equal(M,M.T)
        assert np.all(M>=0)
        cache={}
        def H(L,R):
            key=xkey(L)
            if key not in cache:cache[key]=L.astype(object)@M
            return int(cache[key]@R)
        def me(u,v):return np.tile(np.outer(u,v).ravel(),2)
        def ed(u,v):return (edge*np.outer(u,v)).ravel()
        z0=me(ones,ones);prices_min={};tested=Counter()
        def add(kind,val):
            tested[kind]+=1
            if kind not in prices_min or prices_min[kind]>val:prices_min[kind]=val
        for i,S in enumerate(area):
            N=1-S;ss=1-2*S
            ff=((b.denominator*edge-8*b.numerator)*np.outer(N,N)).ravel()
            direct=F(H(ff,z0),2*b.denominator)
            comp=F(H(ed(ones,ones),me(ss,ss)),2)+H(ed(ones,S),me(ss,ones))-4*b*H(me(N,N),z0)
            for x,y in pairs:
                A,B=area[x],area[y];ell=A+B
                if (S*ell).any():continue
                union=lambda v:all(m&k for m in ms[S==1] for k in ms[v==1])
                g=1/cap if union(A) and union(B) else (1-2*cap)/cap
                gn=F(1) if i==0 else 1-2*cap
                local=F(H(ff,me(ell,ell)),2*b.denominator)
                sym=F(H(ff,me(A,A))+H(ff,me(B,B)),2*b.denominator)
                gain=H(ed(A,B),me(A,B))
                first=H(ed(N,A),me(B,ones))-H(ed(N,B),me(A,ones))
                third=H(ed(ones,A),me(ss,B))-H(ed(ones,B),me(ss,A))+H(ed(S,A),me(B,ones))-H(ed(S,B),me(A,ones))
                norm=H(ed(N,A),me(B,ell))-H(ed(N,B),me(A,ell))
                add('symmetric',sym-(1-2*cap)**2*gain)
                for sg in (-1,1):
                    add('ordinary',direct+sg*g*first-g*g*gain)
                    add('companion',comp+sg*g*third-g*g*gain)
                    add('mass_normalized',local+sg*gn*norm-gn*gn*gain)
        vecs=np.array([cap.numerator-cap.denominator*S for S in area[1:]],dtype=object)
        for key,(q,d) in known.items():
            B=(q.astype(object)@M).reshape(2,n,n).sum(axis=0)
            pre=vecs@B@vecs.T
            for i,j in combinations(range(len(vecs)),2):
                add('product_three',F(int(pre[i,j]),d*cap.denominator**2))
        costs={k:str(v/den) for k,v in prices_min.items()};assert min(prices_min.values())>=0
        out[tag]=dict(snapshot=a0['snapshot'],tests=dict(tested),minimum=costs)
        print(tag,sum(tested.values()),{k:float(F(v)) for k,v in costs.items()},flush=True)
    (work/'upt_transport_barrier.json').write_text(json.dumps(out,indent=2)+'\n','utf8')
if __name__=='__main__':
    from collections import Counter
    main()
