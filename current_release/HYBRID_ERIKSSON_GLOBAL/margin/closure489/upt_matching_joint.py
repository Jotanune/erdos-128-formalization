import os
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):os.environ[v]='1'
from residue_separation import *
from hashlib import sha256
from itertools import combinations, permutations
from math import gcd
from functools import reduce
def matchtype():
    choices=[i for i,G in enumerate(TYPES) if all(sum(row)==1 for row in G)];assert len(choices)==1
    return choices[0]
@lru_cache(None)
def kernel(ti):
    ref=TYPES[ti];ms=masks(ref);size=len(ms);lut=np.full(16,-1);lut[ms]=np.arange(size)
    canon=sum(ref[u][v]<<j for j,(u,v) in enumerate(combinations(range(4),2)))
    S=np.array(list(permutations(range(8))),dtype=np.uint8).T
    codes=json.loads((h/'audit/bridge_tables.json').read_bytes())['graph8_masks'];out=[]
    for ci,code in enumerate(codes):
        A=np.zeros((8,8),dtype=np.int16)
        for k,(i,j) in enumerate(combinations(range(8),2)):A[i,j]=A[j,i]=code>>k&1
        z=sum(A[S[i],S[j]]<<k for k,(i,j) in enumerate(combinations(range(4),2)))
        q=S[:,z==canon];ix=0
        for e,a,b in [(0,4,5),(1,6,7)]:
            v=A[q[a],q[b]].astype(np.int32)
            for s in (a,b):
                cc=sum(A[q[j],q[s]]<<j for j in range(4));idx=lut[cc];assert (idx>=0).all();v=v*size+idx
            ix=ix*(2*size**2)+v
        col,counts=np.unique(ix,return_counts=True)
        out.append((col,counts))
    return size,out
def prices(ti,b,cap):
    ms=masks(TYPES[ti]);n=len(ms);ans={};indicator=np.arange(n);e=np.arange(2).reshape(2,1,1);ones=np.ones((2,n,n),dtype=np.int64)
    def add(key,arr,D):
        arr=np.array(np.broadcast_to(arr,(2,n,n))).astype(np.int64)
        g=reduce(gcd,(abs(int(y)) for y in arr.ravel()),D)
        ans[key]=(arr.ravel()//g,D//g)
    def sympair(f,g):return (np.outer(f,g)+np.outer(g,f))
    for k in range(1,1<<n):
        ix=np.flatnonzero([k>>i&1 for i in range(n)])
        if any(ms[a]==0 for a in ix) or any(not (ms[a]&ms[c]) for a,c in combinations(ix,2)):continue
        S=(np.array([k>>i&1 for i in range(n)])).astype(np.int64);u=1-S
        name='.'.join(map(str,ms[ix]))
        # All three ordered-pair functions are exchangeable under swapping their two free positions.
        add('L:'+name,2*cap.numerator*ones-cap.denominator*(S[:,None]+S[None,:]),2*cap.denominator)
        add('F:'+name,(b.denominator*e-8*b.numerator)*np.outer(u,u),2*b.denominator)
        add('D:'+name,(cap.numerator*(S[:,None]+S[None,:])-cap.denominator*(S[:,None]+S[None,:])*e),2*cap.denominator)
    # Blockwise Mantel slack for two disjoint opposite cells; measure allowed and missing edges separately.
    for i,j in combinations(range(n),2):
        if not (int(ms[i]).bit_count()==int(ms[j]).bit_count()==2 and not(ms[i]&ms[j])):continue
        S=(indicator==i).astype(np.int64);U=(indicator==j).astype(np.int64);K=sympair(S,U)
        add('Z:'+str(ms[i])+'.'+str(ms[j]),(1-e)*K,2)
    return ans
def main():
    q0=json.loads((work/'upt_alpha_gate.json').read_bytes());ti=matchtype();n,tab=kernel(ti);out={}
    for tag,a in q0.items():
        b=F(239,10000);cap=F(93,250);vv=np.load(work/a['snapshot'])['primal']
        p=[max(F(0),F.from_float(float(z))) for z in vv];D=math.lcm(*(v.denominator for v in p));num=np.array([int(v*D) for v in p],dtype=object);D=int(num.sum())
        per=2*n*n;M=np.zeros(per*per,dtype=float);xf=np.asarray([float(z/D) for z in num])
        for z,(ids,counts) in zip(xf,tab):M[ids]+=z*counts/40320
        M=M.reshape(per,per);assert abs(M-M.T).max()<1e-15
        d=prices(ti,b,cap);names=list(d);rows=np.stack([d[k][0]/d[k][1] for k in names])
        pair=rows@M@rows.T; single=rows@M.sum(axis=1);tested=len(names)*(len(names)+1)//2
        distinct=[]
        for i,j in combinations(range(len(names)),2):
            if pair[i,j]<-1e-15 and min(single[i],single[j])>=0:distinct.append((pair[i,j],i,j))
        def exact(arr):
            return F(sum(int(z)*sum(int(x)*int(v) for x,v in zip(counts,arr[ids])) for z,(ids,counts) in zip(num,tab)),D*40320)
        ans=[]
        for _,i,j in sorted(distinct)[:8]:
            v,dv=d[names[i]];w,dw=d[names[j]]
            z=exact(np.outer(v,w).ravel())/(dv*dw);u=exact(np.repeat(v,per))/dv;u2=exact(np.repeat(w,per))/dw
            assert z<0<=min(u,u2)
            ans.append(dict(left=names[i],right=names[j],price=str(z),separate=[str(u),str(u2)]))
        out[tag]=dict(snapshot=a['snapshot'],type=ti,primitives=len(names),products=tested,min_pair=float(pair.min()),new_pairs=len(distinct),accepted=ans)
        print(tag,out[tag]['products'],len(distinct),[(y['left'],y['right'],float(F(y['price']))) for y in ans[:3]],flush=True)
    (work/'upt_matching_joint.json').write_text(json.dumps(out,indent=2)+'\n','utf8')
if __name__=='__main__':main()
