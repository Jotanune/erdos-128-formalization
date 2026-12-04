import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from slab_soft_beta import *
from math import lcm
from collections import Counter
edges=np.load(h/"c2_global"/"edge_flags.npz")["K"]
@lru_cache(None)
def erdir(key,mode,vs,co):
 a=np.asarray(raw[key]).reshape(410,-1,len(co)).astype(object)
 if mode=="L":return a[:,vs[0],:]
 v=np.array(vs,dtype=object);assert v.size**2==a.shape[1];return np.stack([a[:,:,j]@(v[:,None]*v[None,:]).ravel() for j in range(len(co))],axis=1)
@lru_cache(None)
def edge_der(key,s):
 v=np.array(list(map(int,s.split(","))),dtype=object)
 M=edges[:,:,0].astype(object)
 if key=="variance_edge":M=M+edges[:,:,5]-edges[:,:,6]
 return M@(v[:,None]*v[None,:]).ravel()
def evaluate(path,delta):
 cert=json.loads(path.read_bytes());b,lo,hi=map(F,(cert["b"],cert["lo"],cert["hi"]))
 assert 3*F(1,125)<b-delta<b and 8*b<lo
 origcol=list(map(F,cert["columns"]));assert len(origcol)==410 and max(origcol)==F(cert["exact"])
 alt=np.array(origcol,dtype=object);summar=Counter()
 for label,ww in cert["active_rows"]:
  w=F(ww);k=label[0];assert w>0
  if k.startswith("gram_") or k in ("lower","upper","cut_R") or k.startswith(("LG_","RHOSOS_")):continue
  if k in ("C060a","C060b","C086all","C086centre","variance_edge"):
   debit=(4*delta*w/40320)*edge_der(k,label[1])
  elif k=="HC" or k.startswith(("ARMS_","BAL_","CUB_","RATES_")):debit=8*delta*w
  else:
   k,mode,vs,co=label;vs=tuple(map(int,vs));co=tuple(map(F,co))
   if k in ("edgebase","edgesh","nebase"):dif=(0,delta)
   else:
    # Components that involve theta must retain their signs when it changes.
    d=F(1,2)-co[0];kap=co[6];theta=1-2*(co[8]+d);ell=4*co[2]/theta
    absdif=delta_coef(k,co,b,b-delta,hi)
    if theta!=1 and not upt.certify(theta,b-delta,d,kap,ell,hi)[0]:
     theta=upt.strengthened_theta(b-delta,d,kap,ell,hi)
    dif=tuple(t-u for t,u in zip(der(b-delta,d,kap,ell,theta),co))
    assert tuple(map(abs,dif))==absdif
   n=lcm(*(F(z).denominator for z in dif))
   debit=(w/(40320*n))*(erdir(k,mode,vs,co)@np.array([int(n*z) for z in dif],dtype=object))
  alt+=debit
 return {"bin":[str(lo),str(hi)],"old":str(b),"trial":str(b-delta),"oldmax":str(max(origcol)),"max":str(max(alt)),"ix":int(np.argmax(alt)),"pass":max(alt)<0,"column":list(map(str,alt))}
if __name__=="__main__":
 t=sys.argv[1];d=h/"ENTREGA_489"/("global_"+t);manifest=json.loads((d/"FREEZE.json").read_bytes())
 for delta in map(F,sys.argv[2:]):
  r=[evaluate(d/e["proof"],delta) for e in manifest["bins"]];top=max(F(z["max"]) for z in r)
  print(delta,top<0,float(top),[z["ix"] for z in r],flush=True)
  result=dict(trial=r[0]["trial"],delta=str(delta),all=top<0,bins=r)
  (work/("slab_shift_"+t+"_"+str(delta.numerator)+"d"+str(delta.denominator)+".json")).write_text(json.dumps(result,indent=2),"utf8")

