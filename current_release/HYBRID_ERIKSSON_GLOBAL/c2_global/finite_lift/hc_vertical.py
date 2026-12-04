"""Audit 410 outer matrices and 5,740 HC prices with 410-bit vertical slices.

An index in a slice is always an eight-host index. No graph realizability
assumption is needed to verify the integer operations across columns.
"""
import os,json,itertools,hashlib,time
from pathlib import Path
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
ALL=(1<<410)-1
def mask(bits):return sum(int(bool(v))<<i for i,v in enumerate(bits))
def union(ms):
 v=0
 for m in ms:v|=m
 return v
def move(m,p):return sum(((m>>p[i])&1)<<i for i in range(6))
def sw(a,v):return a if v==0 else 0 if v==a else v
def eqmask(planes,v):
 z=ALL
 for i,m in enumerate(planes): z&=m if v>>i&1 else ALL^m
 return z
def build_planes(xs,width):return [mask([(x>>t)&1 for x in xs]) for t in range(width)]
def add(acc,carry):
 for i in range(len(acc)):
  if carry==0:break
  a=acc[i];acc[i]=a^carry;carry=a&carry
 assert carry==0
def main():
 t=time.monotonic();book=json.loads((P/"hc_outer_data.json").read_bytes());s=json.loads((P/"hc_six_data.json").read_bytes());orig=json.loads((P/"hc243_permutation_counts.json").read_bytes())
 coreMat=s["matrices"];targs=s["active"];ed=list(itertools.combinations(range(6),2));raws=book["host8"];matrix=[[mask([v>>(8*i+j)&1 for v in raws]) for j in range(8)] for i in range(8)]
 data=[];expected=[[[0]*16 for z in range(3)] for q in range(14)]
 posSig=[]
 for nm in orig["names"]:
  _,sid,ell,word=nm.split("_");sid=int(sid);c=coreMat[sid];ms=[m for m in range(64) if all(not(c>>(6*i+j)&1 and m>>i&1 and m>>j&1) for i,j in ed)];posSig.append([m for m,x in zip(ms,word) if x=="+"])
 def sign(ms,pos):return union(eqmask(ms,i) for i in pos)
 for tix in range(56):
  a,b=divmod(tix,7);y=sw(a,b+1);r=[sw(a,sw(b,i+1)+1) for i in range(6)]
  rec=[v[tix] for v in book["outer"]];co=[z%64 for z in rec];ranks=[(z>>6)%1024 for z in rec];ls=[(z>>16)%64 for z in rec];rs=[(z>>22)%64 for z in rec]
  cp=build_planes(co,6);lp=build_planes(ls,6);rp=build_planes(rs,6);positions=[[r[(s["ranks"][rank]>>(3*j))&7] for j in range(6)] for rank in ranks];pp=[build_planes([p[i] for p in positions],3) for i in range(6)]
  rows=[[eqmask(pp[i],v) for v in range(8)] for i in range(6)];cmap=[eqmask(cp,k) for k in range(38)];assert union(cmap)==ALL
  for i in range(6):
   assert rows[i][a]==rows[i][y]==0 and union(rows[i])==ALL
   assert union(rows[i][v]&matrix[v][a] for v in range(8))==lp[i]
   assert union(rows[i][v]&matrix[v][y] for v in range(8))==rp[i]
  for i,j in ed:
   assert not any(rows[i][v]&rows[j][v] for v in range(8))
   physical=union(rows[i][v]&rows[j][w]&matrix[v][w] for v in range(8) for w in range(8))
   assert physical==union(cmap[k] for k,c in enumerate(coreMat) if c>>(6*i+j)&1)
  data.append([cp,pp,lp,rp])
  for idx,k in enumerate(targs):
   marked=cmap[k];au=book["aut"][k]
   for ir in au:
    w=s["ranks"][ir];p=[(w>>(3*i))&7 for i in range(6)];pa=sign([lp[j] for j in p],posSig[idx]);pb=sign([rp[j] for j in p],posSig[idx]);same=marked & (ALL^(pa^pb))
    add(expected[idx][0],marked);add(expected[idx][1],same);add(expected[idx][2],same&matrix[a][y])
 for k,vs in enumerate(expected):
  for h, row in enumerate(orig["primitives"][k]):
   counts=[sum(((w>>h)&1)<<i for i,w in enumerate(stream)) for stream in vs]
   assert [counts[0],counts[2],2*counts[1]-counts[0]]==row
 payload=dict(original_edge_lanes=matrix,outer_planes=data,physical_counter_lanes=expected)
 f=P/"hc243_vertical.json";f.write_text(json.dumps(payload,separators=(",",":")),encoding="utf-8")
 rec=dict(hosts=410,rows=14,matched_exact_counts=17220,matched_prices=5740,ordered_free_slots=56,bits_per_mask=410,max_error=0,sha256=hashlib.sha256(f.read_bytes()).hexdigest(),wall_seconds=time.monotonic()-t)
 print(rec);(P/"hc243_vertical_receipt.json").write_text(json.dumps(rec,indent=2),encoding="utf-8")
if __name__=="__main__":main()

