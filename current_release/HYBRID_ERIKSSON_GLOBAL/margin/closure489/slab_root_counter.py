import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from slab_column_transfer import *
import hashlib,itertools
from collections import Counter
@lru_cache(None)
def root_prob():
    # Count only the probability of the labelled root; no purchase, Gram matrix or 8-host sign is rebuilt.
    maps=orig.gen_tf_graphs_up_to(8);answer={}
    for t in (4,5,6):
        E=tuple(itertools.combinations(range(t),2));code_to_id={};rot={}
        for i,A in enumerate(maps[t][1]):
            enc={sum(int(A[p[u]][p[v]])<<k for k,(u,v) in enumerate(E)) for p in itertools.permutations(range(t))}
            rot[i]=len(enc)
            for code in enc:
                assert code not in code_to_id;code_to_id[code]=i
        n=math.comb(8,t);indices=list(itertools.combinations(range(8),t))
        for i in rot:answer[t,i]=np.full(410,F(0),dtype=object)
        for g,A in enumerate(maps[8][1]):
            ct=Counter(code_to_id[sum(int(A[p[u]][p[v]])<<k for k,(u,v) in enumerate(E))] for p in indices)
            assert sum(ct.values())==n
            for i,num in ct.items():answer[t,i][g]=F(num,n*rot[i])
    return answer
def replay(d,cert,delta):
    b,lo,hi=map(F,(cert["b"],cert["lo"],cert["hi"]))
    assert b==F(3,125) and F(23999999,10**9)<=b-delta and 8*b<lo<hi
    cols=np.array(list(map(F,cert["columns"])),dtype=object);assert len(cols)==410 and max(cols)==F(cert["exact"])
    types=root_prob()
    for label,ww in cert["active_rows"]:
        w=F(ww);k=label[0];assert w>0
        if k.startswith("gram_") or k in ("lower","upper","cut_R") or k.startswith(("LG_","RHOSOS_")):continue
        if k in ("C060a","C060b","C086all","C086centre","variance_edge"):
            debit=(4*delta*w/40320)*edge_der(k,label[1])
        elif k=="HC" or k.startswith(("ARMS_","BAL_","CUB_","FCUB_","RATES_")):
            if k=="HC":t,n=6,int(label[1])
            else:
                s=k.split("_");t,n=(5,int(s[1])) if s[0] in ("BAL","CUB","FCUB") else (int(s[1]),int(s[2]))
            debit=8*delta*w*types[t,n]
        else:
            k,mode,vs,co=label;vs=tuple(map(int,vs));co=tuple(map(F,co))
            if k in ("edgebase","edgesh","nebase"):assert co==(1,-b);dif=(0,delta)
            else:
                d0=F(1,2)-co[0];kap=co[6];theta=1-2*(co[8]+d0);ell=4*co[2]/theta
                assert theta==1 or upt.certify(theta,b-delta,d0,kap,ell,hi)[0]
                dif=tuple(t-u for t,u in zip(der(b-delta,d0,kap,ell,theta),co))
                assert tuple(map(abs,dif))==delta_coef(k,co,b,b-delta,hi)
            n=lcm(*(F(z).denominator for z in dif))
            debit=(w/(40320*n))*(erdir(k,mode,vs,co)@np.array([int(n*z) for z in dif],dtype=object))
        cols+=debit
    return dict(bin=[str(lo),str(hi)],base=str(b),trial=str(b-delta),max=str(max(cols)),negative=sum(x<0 for x in cols),column=list(map(str,cols)))
def main():
 b=F(3,125);delta=F(1,10**9);d=h/"c4_master";path=d/"c5window240_partition.json";p=read(path)
 accepted=sorted(p["accepted"],key=lambda a:F(a[1]));assert not p["open"] and not p["left"]
 last=F(1243,5000);out=[]
 for n,l,u,m in accepted:
    f=d/(n+".json");c=read(f);assert F(l)==last and F(l)<F(u) and (l,u,m)==(c["lo"],c["hi"],c["exact"]);last=F(u)
    r=replay(d,c,delta);r["base_file"]=str(f.relative_to(h));r["sha256"]=hashlib.sha256(f.read_bytes()).hexdigest();out.append(r)
 assert last==F(3197,10000)
 print([(v["negative"],float(F(v["max"]))) for v in out])
 file=work/"cheap_23999999_slab_counter.json"
 file.write_text(json.dumps(dict(b=str(b-delta),all=all(x["negative"]==410 for x in out),bins=out),indent=2),"utf8")
if __name__=="__main__":
 import math
 def read(p):return json.loads(p.read_bytes())
 main()
