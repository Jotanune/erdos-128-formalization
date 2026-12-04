from pathlib import Path
import math,json,hashlib,os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
from fractions import Fraction as F
HERE=Path(__file__).resolve().parent
r=json.loads((HERE.parent/"ratchet/c3w243_receipt.json").read_bytes());v=list(map(F,r["ceilings"]));assert len(v)==410 and max(v)==F(r["maximum"])
D=math.lcm(*(x.denominator for x in v));n=[int(x*D) for x in v]
source="""import OrbitEight
import Mathlib.Tactic.NormNum

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace HybridFiniteLift.C243
open scoped BigOperators

def columns : List Int := ["""+",\n".join(map(str,n))+"""]
def denominator : Int := """+str(D)+"""
def worst : Int := """+str(max(n))+"""
theorem size : columns.length = 410 := by decide
theorem denom_pos : 0 < denominator := by decide
theorem worst_neg : worst < 0 := by decide
theorem checked : columns.all (fun z => decide (z ≤ worst)) = true := by decide

def num (i : Fin 410) : Int :=
  columns[i.val]'(by simpa only [size] using i.isLt)
theorem num_le (i : Fin 410) : num i ≤ worst := by
  apply of_decide_eq_true
  exact List.all_eq_true.mp checked (num i) (List.getElem_mem ..)

noncomputable def price (i : Fin 410) : ℝ := (num i : ℝ) / (denominator : ℝ)
noncomputable def cap : ℝ := (worst : ℝ) / (denominator : ℝ)
theorem cap_neg : cap < 0 := by
  exact div_neg_of_neg_of_pos (by exact_mod_cast worst_neg) (by exact_mod_cast denom_pos)
theorem price_le (i : Fin 410) : price i ≤ cap := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast num_le i) (by exact_mod_cast denom_pos.le)

/-- Exact recipe interface: the physical row average on each numbered representative is
the corresponding rational entry. The 410-entry strict sign and finite-law argument follow. -/
theorem finite_certificate {V : Type*} [Fintype V] (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (one : ∑ v, w v = 1) (G : TFGraph V)
    (rep : Fin 410 → TFGraph Positions) (witness : ∀ H, CatalogueWitness rep H)
    (row : TFGraph Positions → ℝ) (priced : ∀ h, orbit8 row (rep h) = price h) :
    expectation Positions w (fun x => row (induced G x)) < 0 := by
  classical
  let m := sampleWeight (I := Positions) w
  let k := fun x : Positions → V => (witness (induced G x)).index
  have hm (h : Fin 410) : 0 ≤ typeMass m k h :=
    typeMass_nonneg m (sampleWeight_nonneg hw) k h
  have norm : ∑ h : Fin 410, typeMass m k h = 1 :=
    (typeMass_sum m k).trans (sampleWeight_sum w one)
  rw [classified_orbit w G rep witness row]
  simp only [priced]
  calc
    ∑ h, typeMass m k h * price h ≤ ∑ h, typeMass m k h * cap :=
      Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (price_le h) (hm h))
    _ = cap := by rw [← Finset.sum_mul, norm, one_mul]
    _ < 0 := cap_neg

end HybridFiniteLift.C243
#print axioms HybridFiniteLift.C243.checked
#print axioms HybridFiniteLift.C243.finite_certificate
"""
(HERE/"Prices243.lean").write_text(source,encoding="utf-8")

