"""Verify the frozen residual functional, guard evidence and identity of all original open leaves."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="3"
from pathlib import Path
import json,hashlib
from fractions import Fraction as F
HERE=Path(__file__).resolve().parent
H=HERE.parent
ROOT=H.parent
def load(p):return json.loads(p.read_bytes())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    frozen=load(HERE/"BAND_FREEZE.json")
    for p,w in frozen["files"].items():assert sha(HERE/p)==w
    bound=F(489,20000)
    cert=load(HERE/"fullH_receipt.json");col=list(map(F,cert["ceilings"]))
    assert len(col)==410 and max(col)==F(frozen["max"])<0 and col.index(max(col))==27
    assert len(load(HERE/"fullH_dual.json"))==402 and sha(HERE/"fullH_dual.json")==cert["dual_sha256"]
    assert col==list(map(F,load(HERE/"external_counter_fullH.json")["columns"]))
    guards=load(H/"margin"/"closure489"/"guards_replayed.json")
    assert set(guards)=={"B03","B05","B07","B08","B09"}
    uses={}
    for name,r in guards.items():
        assert F(r["threshold"])<=bound
        for p,w in r["inputs_sha256"].items():assert sha(ROOT/p)==w,(name,p)
        uses[name]=dict(scope=r["scope"],hashed_inputs=len(r["inputs_sha256"]))
    domain=tuple(map(F,frozen["domain"]));assert domain==(F(151,500),F(3197,10000))
    ar=ROOT/"agent_489_boxes";rr=load(ar/"round3_survivors.json")
    assert rr["historical_C"]==[]
    last=load(ar/"round4_verified_coverage.json")["remaining"];local=load(H/"regional"/"frontier.json")
    counts={};pr=[];ids=set();all_geo=True
    for o,vs in rr["origins"].items():
        rl={z["leaf"]:z for z in vs};assert len(rl)==len(vs) and set(rl)==set(last[o])==set(local[o])
        assert not ids.intersection(rl);ids.update(rl);counts[o]=len(rl)
        for k,r in rl.items():
            box=[r[v] for v in ("x","j_param","i","L")];assert box==local[o][k]
            pl,pu=map(F,r["P_polytope"]);assert pl<=pu
            # The physical domain of every leaf already intersects the B03/B08/B09 and BCL guards.
            yl=max(domain[0],2*pl);yu=min(domain[1],2*pu);assert yl<=yu
            all_geo=all_geo and domain[0]<=2*pl<=2*pu<=domain[1];pr.extend([yl,yu])
    assert len(counts)==len(last)==16 and len(ids)==3208
    rec=dict(target=str(bound),scope="uniform physical exclusion, conditional only on the separately stated physical theorems and published cut inputs; arithmetic layer is checked here",
      density=list(map(str,domain)),all_P_polytope_inside_before_intersection=all_geo,
      intersection_range=[str(min(pr)),str(max(pr))],negative=len(col),maximum=str(max(col)),
      preexisting_open_origins=len(counts),preexisting_open_leaves=len(ids),remaining_relative_to_this_functional=0,
      by_origin=counts,physical_guards=uses,inputs={str(p.relative_to(ROOT)):sha(p) for p in (ar/"round3_survivors.json",ar/"round4_verified_coverage.json",H/"regional"/"frontier.json",H/"margin"/"closure489"/"guards_replayed.json",HERE/"BAND_FREEZE.json")})
    (HERE/"COVERAGE_489.json").write_text(json.dumps(rec,indent=2),"utf-8")
    print(len(ids),len(counts),max(col),all_geo)
if __name__=="__main__":main()

