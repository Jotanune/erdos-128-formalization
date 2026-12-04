from probe import OUT,B,out,BASE
from common2 import *
from functools import lru_cache

def entries():
    specs=[]; canon={}
    for h,A in enumerate(graphs()[4][1]):
        pid=sum(A[i][j]<<k for k,(i,j) in enumerate(itertools.combinations(range(4),2)))
        signs=set();valid=masks(A)
        for i in range(4):
            N=frozenset(f for f in valid if f>>i&1)
            for S in [N]+[frozenset({f}) for f in N]+[N-{f} for f in N]+[frozenset(f for f in N if (f>>j&1)==v) for j in range(4) for v in (0,1)]:
                if S:signs.add(sum(1<<j for j in S))
        canon[pid]=(h,sorted(signs))
        specs.extend((h,s) for s in sorted(signs))
    return specs,canon

def build():
    specs,canon=entries();idx={z:i for i,z in enumerate(specs)};arr=np.zeros((len(idx),410,9),dtype=np.int32)
    pairs=list(itertools.combinations(range(4),2))
    for k,H in enumerate(graphs()[8][1]):
        a=np.array(H,dtype=np.int16);typ=sum(a[P8[i],P8[j]]<<j0 for j0,(i,j) in enumerate(pairs))
        ps=np.vstack([sum(a[P8[i],P8[j]]<<i for i in range(4)) for j in range(4,8)])
        ed=a[P8[6],P8[7]]
        for pid,(h,ss) in canon.items():
            w=np.where(typ==pid)[0]
            if not len(w):continue
            pp=ps[:,w];e=ed[w]
            for s in ss:
                membership=np.array([(s>>j)&1 for j in range(16)],dtype=np.int16)
                m=membership[pp];pm=1-2*m;v=pm[0];vv=v*pm[1];ret=(1-m[2])*(1-m[3]);ei=e*ret
                vv3=vv*pm[2];vv4=vv3*pm[3]
                arr[idx[h,s],k]=[len(w),v.sum(),vv.sum(),ei.sum(),(v*e).sum(),(vv*ei).sum(),(vv*ret).sum(),vv3.sum(),vv4.sum()]
    np.savez_compressed(OUT/"independent_offer_table.npz",K=arr,spec=np.array(specs));return arr,specs

def rules(b):
    ref=[-2*b,-4*b,-2*b,F(1,2),F(1,2),0,0,0,0];ans={"plain":ref}
    for nm,eta,kap in (("half",F(1),F(1,8)),("third",F(1,4),F(1,12))):
        c=ref.copy();c[5]=-eta;c[6]=2*eta*kap;ans[nm]=c
    c=ref.copy();c[5]=-1;c[7]=F(4,27);c[8]=F(4,27);ans["cubic"]=c
    return ans

def table_data():
    p=OUT/"independent_offer_table.npz"
    if not p.exists():return build()
    z=np.load(p);return z["K"],list(map(tuple,z["spec"].tolist()))

def inspect():
    raw,spec=table_data();rec={}
    names=[("489_EG",OLD/"master_EG_489_20000_d.npz",F(489,20000))]
    if (OUT/"global488_primal.npz").exists():names.append(("488",OUT/"global488_primal.npz",B))
    for tag,path,b in names:
        p=np.load(path)["primal"];dec=[F(str(z)) for z in p];cases=[]
        for nm,c in rules(b).items():
            den=math.lcm(*(F(z).denominator for z in c));int_c=np.array([int(z*den) for z in c],dtype=np.int64)
            columns=raw@int_c;sl=columns@p/(den*40320);ix=int(sl.argmin())
            exact=sum(x*int(y) for x,y in zip(dec,columns[ix]))/(40320*den)
            cases.append({"kind":nm,"count_negative":int(sum(sl< -1e-10)),"minimum":str(exact),"display":float(exact),"H4":spec[ix][0],"signature_mask":spec[ix][1]})
        rec[tag]=cases;print(tag,[(z["kind"],z["count_negative"],z["display"]) for z in cases],flush=True)
    out("independent_offer_probe.json",rec)
if __name__=="__main__":inspect()

