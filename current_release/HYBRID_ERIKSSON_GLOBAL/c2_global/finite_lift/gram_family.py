from catalogue import *
import math,pickle,gzip
from collections import defaultdict
from fractions import Fraction as F
from verify_zero_float import gen_tf_flags
def enumerate_assignments(t):
    k=(8-t)//2;w=[]
    for p in itertools.permutations(range(8),t):
        tail=tuple(j for j in range(8) if j not in p)
        for left in itertools.combinations(tail,k):
            right=tuple(j for j in tail if j not in left)
            w.append(p+left+right)
    return np.array(w,dtype=np.int16).T
def arr(v):return "#["+",".join(map(str,v))+"]"
def main():
    start=time.monotonic();G=gen_tf_graphs_up_to(8);G[0]=([0],[[]])
    dual=json.loads((HERE.parent/"ratchet/c3w243_dual.json").read_bytes());rs=defaultdict(list)
    for r in dual:
        if r["family"].startswith("gram_"):
            _,t,i=r["family"].split("_");rs[int(t),int(i)].append(r)
    with gzip.open(HERE.parent.parent/"global/gram.pkl.gz","rb") as f:gram=pickle.load(f)
    lean=['import GramFamilyCore','namespace HybridFiniteLift.Grams','set_option maxRecDepth 100000']
    weighted=[F(0)]*410;counts={};sha=hashlib.sha256();names=[]
    for t in (0,2,4,6):
        k=(8-t)//2;n=t+k;per=enumerate_assignments(t);ca=math.factorial(k)**2
        lut=np.full(1<<(n*(n-1)//2),-1,dtype=np.int32);sizes={};rtypes=sorted(i for t0,i in rs if t0==t)
        for ix in rtypes:
            A=G[t][1][ix];fk,flags=gen_tf_flags(n,t,A);sizes[ix]=len(fk);tab={}
            for j,X in enumerate(flags):
                for w0 in itertools.permutations(range(t,n)):
                    w=tuple(range(t))+w0
                    a=sum(int(X[w[i]][w[l]])<<e for e,(i,l) in enumerate(itertools.combinations(range(n),2)))
                    assert a not in tab or tab[a]==j
                    tab[a]=j;lut[a]=(ix<<12)|j
            lean.append(f'def lookup{t}_{ix} : Array (Nat × Nat) := '+arr(f"({a},{j})" for a,j in sorted(tab.items())))
        matrices={ix:np.zeros((410,s*s),dtype=np.int32) for ix,s in sizes.items()}
        for host,H in enumerate(G[8][1]):
            B=np.array(H,dtype=np.int32);L=per[:t+k];R=np.concatenate((per[:t],per[t+k:]))
            def ids(seq):
                v=np.zeros(per.shape[1],dtype=np.int32)
                for b,(i,j) in enumerate(itertools.combinations(range(n),2)):v+=B[seq[i],seq[j]]<<b
                return lut[v]
            ls,rs0=ids(L),ids(R)
            assert np.array_equal(ls>>12,rs0>>12)
            for i in np.unique(ls>>12):
                if i<0:continue
                l=ls>>12==i;s=sizes[i];a=ls[l]%4096;b=rs0[l]%4096
                matrices[i][host]=ca*np.bincount(a*s+b,minlength=s*s)
        for ix in rtypes:
            m=matrices[ix];orig=gram[t,ix].toarray()
            assert np.array_equal(m,orig),(t,ix,np.max(abs(m-orig)))
            ridx,cidx=np.nonzero(m); nz=m[ridx,cidx].astype(object)
            for ord_index,r in enumerate(rs[t,ix]):
                assert r["kind"]=="S" and len(r["V"])==1 and r["den"]==40320 and list(map(F,r["coeff"]))==[1]
                vec=r["V"][0];w=F(r["weight"]);assert w>=0
                name=f'gram_{t}_{ix}_{ord_index}';names.append(name)
                lean.append(f'def {name} : Recipe := ⟨{t},{k},{code(G[t][1][ix])},lookup{t}_{ix},{arr(vec)},{w.numerator},{w.denominator}⟩')
                vv=np.array([a*b for a in vec for b in vec],dtype=object)
                raw=np.zeros(410,dtype=object);np.add.at(raw,ridx,nz*vv[cidx])
                for host,z in enumerate(raw):
                    sha.update(str(z).encode()+b"\n");weighted[host]+=w*int(z)/40320
            counts[f"{t}_{ix}"]={"flags":sizes[ix],"matrix_entries":m.size,"directions":len(rs[t,ix])}
    lean+=['def active : Array Recipe := '+arr(names),'theorem actual_count : active.size = 360 := by decide','end HybridFiniteLift.Grams']
    (HERE/"GramFamilyData.lean").write_text("\n".join(lean)+"\n",encoding="utf-8")
    (HERE/"gram_weighted_prices.json").write_text(json.dumps(list(map(str,weighted)),indent=1),encoding="utf-8")
    report={"family_counts":counts,"compared_matrix_entries":sum(v["matrix_entries"] for v in counts.values()),"directions":len(names),"host_values":len(names)*410,"source_dual":hashlib.sha256((HERE.parent/"ratchet/c3w243_dual.json").read_bytes()).hexdigest(),"host_values_sha256":sha.hexdigest(),"seconds":time.monotonic()-start}
    (HERE/"gram_family_receipt.json").write_text(json.dumps(report,indent=2),encoding="utf-8");print(len(names),report["compared_matrix_entries"],report["seconds"])
if __name__=="__main__":main()

