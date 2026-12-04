import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import json,sys,math,itertools,gzip,pickle
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict
work=Path(__file__).resolve().parent
h=work.parents[1]
sys.path.insert(0,str(h/"sources"/"second"/"verify"));import verify_zero_float as orig
Gs=orig.gen_tf_graphs_up_to(6)
@lru_cache(None)
def orbit(t,a):
 g=Gs[t][1][a]; pairs=list(itertools.combinations(range(t),2))
 aut=sum(all(g[i][j]==g[s[i]][s[j]] for i,j in pairs) for s in itertools.permutations(range(t)))
 assert aut>=1 and math.factorial(t)%aut==0
 return Q(aut,math.factorial(t))
def quartic(b,k,l,w,R,theta):
 po=[theta*R*l*l,theta*R*(2*l-l*l)-4*l*R,theta*R*(1-2*l)+4*l*R+8*l*b*w,-theta*R+8*l*b*(w+k),8*l*b*k]
 def cell(a,e,depth):
  local=[sum(po[i]*math.comb(i,j)*a**(i-j)*(e-a)**j for i in range(j,5)) for j in range(5)]
  coeff=[sum(local[j]*Q(math.comb(i,j),math.comb(4,j)) for j in range(i+1)) for i in range(5)]
  if min(coeff)>=0:return 1
  if depth==0 or coeff[0]<0 or coeff[-1]<0:raise ValueError("Bernstein witness unavailable")
  mid=(a+e)/2
  return cell(a,mid,depth-1)+cell(mid,e,depth-1)
 return cell(Q(0),Q(1),15)
def read(p):return json.loads(p.read_bytes())
def step(cert,D):
 b,lo,hi=map(Q,(cert["b"],cert["lo"],cert["hi"]))
 assert Q(23999999,1000000000)<=b-D<b and 8*b<lo<hi
 costs=defaultdict(Q);group=defaultdict(lambda:defaultdict(Q));ngate=0
 for lab,ww in cert["active_rows"]:
  z=lab[0];w=Q(ww);assert w>0
  if z.startswith("gram_") or z in ("cut_R","lower","upper") or z.startswith(("LG_","RHOSOS_")):continue
  if z.startswith("C060") or z.startswith("C086") or z=="variance_edge":
   v=list(map(int,lab[1].split(",")));assert len(v)==10
   costs[z]+=D*w*hi*max(map(abs,v))**2*(8 if z=="variance_edge" else 4)
  elif z=="HC" or z.startswith(("BAL_","ARMS_","CUB_","FCUB_","RATES_")):
   if z=="HC":t,a=6,int(lab[1])
   else:
    fields=z.split("_")
    if fields[0] in ("BAL","CUB","FCUB"):t,a=5,int(fields[1])
    else:t,a=map(int,fields[1:3])
   group[t][a]+=D*8*w*orbit(t,a)
  elif z in ("edgebase","edgesh","nebase"):
   assert tuple(map(Q,lab[3]))==(1,-b) and lab[1]=="S"
   costs[z]+=8*D*w*max(map(abs,lab[2]))**2
  elif z in ("e2sos","t4_3"):
   co=list(map(Q,lab[3]));d=Q(1,2)-co[0];k=co[6];theta=1-2*(co[8]+d);l=4*co[2]/theta
   assert 0<theta<=1 and abs(d)+abs(k)<=Q(1,2) and l>0
   A,B,C=theta*l/2,1-theta,theta/(2*l)
   assert co==[Q(1,2)-d,Q(1,2)+d,A/2,-4*b*A-2*b,-4*b*B,-4*b*C-2*b,k,-k+C/2,-d+B/2]
   if theta<1:
    assert z=="e2sos" and k>=0
    ngate+=quartic(b-D,k,l,Q(1,2)-d,hi-8*(b-D),theta)
   norm=max(map(abs,lab[2]))**2 if lab[1]=="S" else 1
   costs[z]+=D*w*norm*(4*A+4*B+4*C+4)
  else:raise ValueError(z)
 for n,g in group.items():costs["unlabelled_root_"+str(n)]=max(g.values())
 margin=-Q(cert["exact"]);loss=sum(costs.values())
 return dict(lo=str(lo),hi=str(hi),b=str(b-D),margin=str(margin),loss=str(loss),remaining=str(margin-loss),passes=margin>loss,
  family_slacks={s:str(v) for s,v in costs.items()},Bernstein_leaves=ngate,
  labels={str(t):{str(k):str(v) for k,v in g.items()} for t,g in group.items()})
def main():
 t=sys.argv[1]
 if t=="c5window240":
  d=h/"c4_master";part=read(d/(t+"_partition.json"));assert not part["open"] and not part["left"]
  manifest={"bins":[{"proof":z[0]+".json"} for z in sorted(part["accepted"],key=lambda z:Q(z[1]))]}
 else:
  d=h/"ENTREGA_489"/("global_"+t);manifest=read(d/"FREEZE.json")
 for delta in map(Q,sys.argv[2:]):
  try:r=[step(read(d/z["proof"]),delta) for z in manifest["bins"]]
  except ValueError as e:print(delta,e);continue
  result=dict(trial=r[0]["b"],delta=str(delta),all=all(x["passes"] for x in r),bins=r)
  print(delta,result["all"],[round(float(Q(x["loss"])/Q(x["margin"])),4) for x in r])
  (work/("slab_orbit_"+t+"_"+str(delta.numerator)+"d"+str(delta.denominator)+".json")).write_text(json.dumps(result,indent=2),"utf8")
if __name__=="__main__":main()

