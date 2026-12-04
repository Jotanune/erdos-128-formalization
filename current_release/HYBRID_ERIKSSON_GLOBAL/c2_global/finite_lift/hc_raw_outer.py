from pathlib import Path
import os,json,itertools
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
def main():
 d=json.loads((P/"hc_outer_data.json").read_bytes());s=json.loads((P/"hc_six_data.json").read_bytes());raw=json.loads((P/"hc243_permutation_counts.json").read_bytes());target=set(s["active"]);seen=set();active=set();perr={};ed=list(itertools.combinations(range(6),2));swap=lambda a,i:a if i==0 else 0 if i==a else i;prof=set()
 for h,m in enumerate(d["host8"]):
  e=lambda x,y:(m>>(x*8+y))&1
  for k,entry in enumerate(d["outer"][h]):
   a,b=divmod(k,7);r=[swap(a,swap(b,z+1)+1) for z in range(6)];y=swap(a,b+1);word=sum(e(r[j],r[l])<<i for i,(j,l) in enumerate(ed));ca=entry%64;seen.add(word)
   if ca in target:active.add(word);prof.add((word,sum(e(z,a)<<i for i,z in enumerate(r)),sum(e(z,y)<<i for i,z in enumerate(r)),e(a,y)))
 print("raw distinct",len(seen),"active raw",len(active),"active ordered decorated raw",len(prof))
if __name__=="__main__":main()

