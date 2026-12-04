"""Generate compact realizations of all 22,960 outer profiles and the rank supports of the 9 patterns."""
import os,json,itertools,sys,math,hashlib
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
from pathlib import Path
from hc_rank_data import rankp
P=Path(__file__).resolve().parent
def main():
 d=json.loads((P/"hc243_factorized.json").read_bytes());s=json.loads((P/"hc_six_data.json").read_bytes());d8=json.loads((P/"catalogue_witnesses.json").read_bytes())["codes"][8];ed=list(itertools.combinations(range(8),2));ix=list(dict.fromkeys(s["active"]))
 macros=s["images"];corecodes=[z[0] for z in macros];assert len(set(corecodes))==38
 h9={corecodes[j]:j for j in ix};aut=[[] for j in range(38)];lookup={}
 for h,vr in enumerate(macros):
  own=corecodes[h]
  for r,q in enumerate(vr):
   assert q not in lookup or lookup[q]==h
   lookup[q]=h
   if q==own:aut[h].append(r)
 assert len(lookup)==5789
 invRank={tuple(rankp(6,i)):i for i in range(720)};swap=lambda a,i: a if i==0 else 0 if i==a else i
 mat8=[]
 for h,w in enumerate(d8):
  m=0
  for k,(i,j) in enumerate(ed):
   if w>>k&1:m|=(1<<(8*i+j))|(1<<(8*j+i))
  mat8.append(m)
 blocks=[];allpr=set();byroot={}
 for h,rows in enumerate(d["outer_pairs"]):
  group=[]
  for t,(j,wp,la,lb,e) in enumerate(rows):
   a,b=divmod(t,7);y=swap(a,b+1);r=[swap(a,swap(b,k+1)+1) for k in range(6)]
   p=tuple((wp>>(3*i))&7 for i in range(6));rr=[r[k] for k in p];rank=invRank[p]
   def edge(v,w):return (mat8[h]>>(v*8+w))&1
   assert all(edge(rr[i],rr[k])==((s["matrices"][j]>>(i*6+k))&1) for i in range(6) for k in range(6))
   assert e==edge(a,y) and la==sum(edge(v,a)<<i for i,v in enumerate(rr)) and lb==sum(edge(v,y)<<i for i,v in enumerate(rr))
   # Six low bits select the core, ten select its isomorphism rank, then 6+6 attachment bits and one edge.
   group.append(j|(rank<<6)|(la<<16)|(lb<<22)|(e<<28));allpr.add((j,la,lb,e))
  blocks.append(group)
 out=dict(host8=mat8,outer=blocks,core=corecodes,aut=aut,active=ix);f=P/"hc_outer_data.json";f.write_text(json.dumps(out,separators=(",",":")),encoding="utf-8")
 print(len(lookup),len(allpr),len(ix),sum(map(len,aut)),hashlib.sha256(f.read_bytes()).hexdigest())
if __name__=="__main__":main()

