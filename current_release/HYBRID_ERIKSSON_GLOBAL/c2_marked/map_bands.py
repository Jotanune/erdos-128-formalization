"""Conservative interval projections of 3,208 archived boxes, without counting an SDP run as proof."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="3"
from pathlib import Path
from fractions import Fraction as F
import json,sys,hashlib
H=Path(__file__).resolve().parents[1]
def main(cut):
    path=H/"regional"/"frontier.json";front=json.loads(path.read_bytes());target=F(489,20000)
    out={}
    for origin,leaves in front.items():
        local={}
        for name,box in leaves.items():
            (xl,xh),z,(il,ih),(ll,lh)=[[F(v) for v in ab] for ab in box]
            assert 0<xl<=xh<=F(1,2) and 0<=ll<=lh
            xh=min(xh,F(4339,10000));il=max(il,F(411,10000))
            lo=max(2*(il+xl*(1-xl)*ll),F(151,500))
            # The B09 open branch also satisfies i + 3/20 (P-151/1000) > 2/47.
            lo_B09=max(lo,2*(F(151,1000)+(F(2,47)-ih)*F(20,3)))
            hi=min(2*(ih+xh*(1-xh)*lh),F(3197,10000))
            assert lo<=lo_B09<=hi
            local[name]={"lo":str(lo),"lo_B09":str(lo_B09),"hi":str(hi),"in":lo_B09>=cut,"cross":lo_B09<cut<=hi}
        out[origin]=local
    flat={k:v for a in out.values() for k,v in a.items()}
    result=dict(target=str(target),cut=str(cut),upper="3197/10000",source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
      status="conditional projection, aggregate lower endpoint; requires exact uniform band certificate",leaves=len(flat),
      wholly=sum(v["in"] for v in flat.values()),crossing=sum(v["cross"] for v in flat.values()),
      enclosed_origins=[o for o,local in out.items() if all(v["in"] for v in local.values())],per_origin={o:{"whole":sum(v["in"] for v in local.values()),"crossing":sum(v["cross"] for v in local.values()),"total":len(local)} for o,local in out.items()},
      lower_range=[str(fn(F(v["lo_B09"]) for v in flat.values())) for fn in (min,max)],
      upper_range=[str(fn(F(v["hi"]) for v in flat.values())) for fn in (min,max)],boxes=out)
    p=H/"c2_marked"/("density_projection_"+str(cut).replace("/","_")+".json")
    p.write_text(json.dumps(result,indent=1),"utf-8")
    print({k:v for k,v in result.items() if k not in ("boxes","per_origin")})
if __name__=="__main__":
    for raw in sys.argv[1:]:main(F(raw))

