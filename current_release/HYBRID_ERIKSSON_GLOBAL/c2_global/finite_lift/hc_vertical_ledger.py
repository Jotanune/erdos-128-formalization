"""Generate the signed split between fourteen HC prices and the other 36 physical prices."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
import json,re,math
from pathlib import Path
from fractions import Fraction
from hc_vertical_final import lean
P=Path(__file__).resolve().parent
def read(n):return (P/n).read_text(encoding="utf-8")
def main():
 d=json.loads(read("hc243_remaining36.json"));src=read("HCRecipeData.lean");weights=[Fraction(int(x),int(y)) for x,y in re.findall(r"by decide,(\d+),(\d+)⟩",src)];assert len(weights)==14
 led=read("LedgerPartsData.lean");den=int(re.search(r"def denom : Int := (\d+)",led)[1]);ed=640000*40320
 ks=[w*den/ed for w in weights];assert all(k.denominator==1 for k in ks)
 def nums(key):
  v=[Fraction(x)*den for x in d[key]];assert all(a.denominator==1 for a in v);return [int(a) for a in v]
 hc=nums("hc_prices");other=nums("other36_prices");assert len(hc)==len(other)==410
 arrays=[f"def {name} : Array Int := #["+ ",".join(map(str,z))+"]" for name,z in [("frozenHcLedger",hc),("frozenOtherLedger",other)]]
 for q,k in enumerate(ks):
  body=[f"theorem weighted{q} (h : Fin 410) : quoted hc{q} (Catalogue.representative h) = ({int(k)}:ℝ)*(frozen{q}.getD h.val 0 : Int)/(C243.Parts.denom:ℝ) := by",
    f"  rw [quoted,charged{q}]\n  norm_num [weight,hc{q},evalDen,C243.Parts.denom]\n  <;> ring"]
  lean(f"HCWeightQuote{q}",[f"HCRecordedPrices{q}","HCLedger"],body)
 body=arrays+["def total14 (h : Fin 410) : Int := "+"+".join(f"{int(k)}*(frozen{q}.getD h.val 0)" for q,k in enumerate(ks)),
 "def accountsOK (j : Nat) : Prop := let h : Fin 410 := ⟨j%410,Nat.mod_lt _ (by decide)⟩; total14 h = frozenHcLedger.getD h.val 0 ∧ frozenHcLedger.getD h.val 0 + frozenOtherLedger.getD h.val 0 = (C243.Parts.pair h).2",
 "instance (j : Nat) : Decidable (accountsOK j) := by unfold accountsOK; infer_instance"]
 lean("HCPhysicalAccounts",[f"HCWeightQuote{q}" for q in range(14)],body)
 for s in range(0,410,40):
  n=min(40,410-s);lean(f"HCSplitAccounts{s}",["HCPhysicalAccounts"],[f"theorem split{s} : ∀ j : Fin {n},accountsOK ({s}+j.val) := by decide"])
 parts=[(s,min(40,410-s)) for s in range(0,410,40)];name=f"split{parts[-1][0]}";size=parts[-1][1]
 for s,n in reversed(parts[:-1]):name=f"(Catalogue.joinRange {s} {n} {size} split{s} {name})";size+=n
 body=["theorem allAccounts : ∀ j : Fin 410,accountsOK j.val := by simpa only [Nat.zero_add] using "+name,
 "theorem certifiedDollars (h : Fin 410) : hcLedger (Catalogue.representative h) = ((frozenHcLedger.getD h.val 0:Int):ℝ)/(C243.Parts.denom:ℝ) := by",
 "  have S := (allAccounts h)\n  unfold accountsOK at S\n  simp only [Nat.mod_eq_of_lt h.isLt,Fin.eta] at S\n  rw [←S.1]\n  simp only [total14,Int.cast_add,Int.cast_mul,Int.cast_ofNat_Int,hcLedger,actual,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,"+",".join(f"weighted{q}" for q in range(14))+"]\n  ring",
 "theorem exact_remainder (h : Fin 410) : hcLedger (Catalogue.representative h) + ((frozenOtherLedger.getD h.val 0:Int):ℝ)/(C243.Parts.denom:ℝ) = C243.Parts.remaining h := by",
 "  have S := (allAccounts h)\n  unfold accountsOK at S\n  simp only [Nat.mod_eq_of_lt h.isLt,Fin.eta] at S\n  rw [certifiedDollars,← add_div,C243.Parts.remaining]\n  exact congrArg (fun z : ℝ => z/(C243.Parts.denom:ℝ)) (by exact_mod_cast S.2)",
 "theorem remaining36_kernel {V : Type} [Fintype V] [DecidableEq V] (w : V → ℝ) (hw : R3Spectral.SparseHalfSuite.capacities w) (G : TFGraph V) (bad : threshold ≤ R3Spectral.SparseHalfSuite.beta (adj G) w) (density : energy (adj G) w ≤ cap/2) (others : TFGraph Positions → ℝ) (gram_prices : ∀ h, Grams.gramLedger (Catalogue.representative h) = C243.Parts.gram h) (other_prices : ∀ h,orbit8 others (Catalogue.representative h)=((frozenOtherLedger.getD h.val 0:Int):ℝ)/(C243.Parts.denom:ℝ)) : expectation Positions w (fun x => others (induced G x)) < 0 := by",
 "  apply surviving36 w hw G bad density others gram_prices\n  intro h\n  rw [other_prices,exact_remainder]"]
 body=["open R3Spectral SparseHalfSuite"]+[x.replace("R3Spectral.SparseHalfSuite.","") for x in body]
 lean("HCClosedInKernel",[f"HCSplitAccounts{s}" for s,n in parts],body)
 print("14 weighted ledgers; 410 HC and 410 other contributions; common denominator",den)
if __name__=="__main__":main()


