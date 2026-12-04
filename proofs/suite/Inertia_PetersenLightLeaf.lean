import Inertia_PetersenCensus
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts
noncomputable section

/-- Two integer endpoint inequalities pay every real mass ratio up to one sixth. -/
theorem light_leaf_budget {a b C D : ℝ} (bp : 0≤b) (light : 6*b≤a)
    (low : C≤240) (high : 12*C+D≤3120) :
    a*b*C/60+b^2*D/120≤4*a*b+2*b^2 := by
  nlinarith only [mul_nonneg (mul_nonneg bp (sub_nonneg.mpr light)) (sub_nonneg.mpr low),
    mul_nonneg (sq_nonneg b) (sub_nonneg.mpr high)]

def interior (v : V (Fin 10)) := interfaceCost (realMatrix Petersen.adjacent) v v/2
def leafBill (C : M (Fin 10)) (a b : ℝ) (i : Fin 60) (v : V (Fin 10)) :=
  a*b*interfaceCost C (hand i) v+b^2*interior v

theorem interior_hand (i : Fin 60) : interior (hand i)=2 := by
  change (∑ s,∑ t,realMatrix Petersen.adjacent s t*hand i s*hand i t)/2=2
  rw [hand_internal];norm_num

theorem light_leaf_response (table : CubicPanelCensus) {C : Fin 10→Fin 10→Bool} (c : CubicPanel C)
    {a b : ℝ} (bp : 0≤b) (light : 6*b≤a) :
    ∃ choice : Fin 60→V (Fin 10),(∀ i,Five (choice i)) ∧
       average uniformHand (fun i=>leafBill (panelMatrix C) a b i (choice i))≤4*a*b+2*b^2 := by
  obtain ⟨pick,five,lower,endpoint⟩ := (table C c).2.2
  let f (i : Fin 60) (s : Fin 10) : ℝ := indicatorBits (pick i) s
  refine ⟨f,fun i=>free_five _ (five i),?_⟩
  let cost i := freeCross C i (pick i)
  let deg i := twiceInternal (pick i)
  have pay i : uniformHand i*leafBill (panelMatrix C) a b i (f i)=
      (a*b/60)*(cost i:ℝ)+(b^2/120)*(deg i:ℝ) := by
    have e := cast_free_cross C i (pick i)
    have d := free_internal (pick i)
    change (1/60)*(a*b*interfaceCost (panelMatrix C) (hand i) (f i)+b^2*(interfaceCost (realMatrix Petersen.adjacent) (f i) (f i)/2))=_
    change (cost i:ℝ)=_ at e;change (deg i:ℝ)=_ at d
    rw [e,d];ring
  change (∑ i,uniformHand i*leafBill (panelMatrix C) a b i (f i))≤_
  simp only [pay,sum_add_distrib,←mul_sum]
  have low : (∑ i,(cost i:ℝ))≤240 := by exact_mod_cast lower
  have high : 12*(∑ i,(cost i:ℝ))+(∑ i,(deg i:ℝ))≤3120 := by exact_mod_cast endpoint
  linarith only [light_leaf_budget bp light low high]
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.light_leaf_budget
#print axioms SparseHalfSuite.PetersenPieces.interior_hand
#print axioms SparseHalfSuite.PetersenPieces.light_leaf_response
