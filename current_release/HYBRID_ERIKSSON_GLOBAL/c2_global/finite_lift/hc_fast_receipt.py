from pathlib import Path
import os,json,hashlib,re
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[key]="1"
P=Path(__file__).resolve().parent
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def main():
 core="HCPacked HCSixData HCSixCore HCRanksDone HCFastTick HCOuter HCBoard HCSupportData HCSupportCore HCPairBitData HCBitLogic HCBitPrice HCThinPrice HCBooks HCLastMile HCBoard240 HCReceiverData HCReceiver HCLaneAll HCReceiverAll HCFinal240".split()
 ranks=json.loads((P/"hc_six_state.json").read_bytes())["done"];lane=json.loads((P/"hc_lane_state.json").read_bytes());rcv=json.loads((P/"hc_receiver_state.json").read_bytes())
 assert not lane["todo"] and not rcv["todo"]
 modules=[f"RankBankAt{a}N{n}" for h,a,n in ranks if h==-1]+[f"HCLaneAt{a}N{n}" for a,n in lane["done"]]+[f"HCReceiversAt{a}N{n}" for a,n in rcv["done"]]+json.loads((P/"hc_cost240_modules.json").read_bytes())+core
 checked={}
 for m in modules:
  r=json.loads((P/(m+"_receipt.json")).read_bytes());sc=P/(m+".lean");assert sha(sc)==r["source"] and sha(P/(m+".olean"))==r["object"] and r["seconds"]<=57
  s=sc.read_text(encoding="utf-8");assert not re.search(r"\b(native_decide|axiom|sorry|admit)\b",s);assert not any(f in r["output"] for f in ["sorryAx","error:","Lean.ofReduceBool"])
  for xs in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",r["output"]):assert set(q.strip() for q in xs.split(",")) <= {"propext","Classical.choice","Quot.sound"}
  checked[m]=r
 out=dict(checked=checked,previous_HC_scope=sha(P/"hc_kernel_receipt.json"),core_rank_lanes_checked=10800,core_label_comparisons=246240,distinct_lanes=225,marked_patterns=9,core_types=38,in_kernel_HC_prices=85,new_second_worst_host=240,outer_pair_witnesses_checked_for_H240=56,charge_total_H240=json.loads((P/"hc243_factorized.json").read_bytes())["charged_numerators"][240],integer_denominator=25804800000)
 f=P/"hc_fast_receipt.json";f.write_text(json.dumps(out,indent=2),encoding="utf-8");print(len(checked),sha(f))
if __name__=="__main__":main()

