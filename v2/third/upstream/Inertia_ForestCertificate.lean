import Inertia_ForestDraw
open Finset R3Spectral
namespace SparseHalfSuite.PentagonForest
open PivotCensus Deletion
noncomputable section

def IndependentInterface (m : Fin 5→Fin 32) : Prop :=
  (∀ i j : Fin 5,¬((m i).val.testBit j.val=true ∧ (m i).val.testBit (j+1).val=true)) ∧
  ∀ i j : Fin 5,¬((m i).val.testBit j.val=true ∧ (m (i+1)).val.testBit j.val=true)

theorem mask_conditions : (∀ m : Fin 32,m.val∈masks ↔ ∀ j : Fin 5,
      ¬(m.val.testBit j.val=true ∧ m.val.testBit (j+1).val=true)) ∧
    ∀ m n : Fin 32,disjoint m.val n.val=true ↔ ∀ j : Fin 5,¬(m.val.testBit j.val=true ∧ n.val.testBit j.val=true) := by decide

theorem admissible_bits (m : Fin 5→Fin 32) (ok : IndependentInterface m) : encode m∈interfaces := by
  apply (admissible _).mpr
  have row i := (mask_conditions.1 (m i)).mpr (ok.1 i)
  have col i := (mask_conditions.2 (m i) (m (i+1))).mpr (ok.2 i)
  change _∈masks ∧ _∈masks ∧ disjoint _ _ ∧ _∈masks ∧ disjoint _ _ ∧ _∈masks ∧ disjoint _ _ ∧ _∈masks ∧ disjoint _ _ ∧ disjoint _ _
  refine ⟨row 0,row 1,col 0,row 2,col 1,row 3,col 2,row 4,col 3,?_⟩
  apply (mask_conditions.2 (m 0) (m 4)).mpr
  intro j pair;exact ok.2 4 j ⟨pair.2,pair.1⟩

variable {I : Type} [Fintype I] [DecidableEq I]

theorem forest_law (R : Rooting I) (m : I→Fin 5→Fin 32) {p : I→ℝ} (hp : capacities p)
    (top : ∀ i,p i≤p (R.root i)) (data : ∀ i,R.parent i≠i →
       (table dots sizes (encode (m i))).1≤20 ∧ (table dots sizes (encode (m i))).2≤7)
    (A : M (I×Fin 5)) (physical : ∀ u v,A u v≤combined R m u v) :
    let w (v : I×Fin 5) := p v.1/5
    ∃ f : Fin 5→Bool→V (I×Fin 5),(∀ k t,f k t∈halves w) ∧
      (∀ v,(∑ k,(f k false v+f k true v))/10=w v/2) ∧
      (∑ k,(energy A (f k false)+energy A (f k true)))/10≤1/50 ∧ beta A w≤1/50 := by
  let f := draw R m p
  let b := beta A (fun v : I×Fin 5=>p v.1/5)
  let H := ∑ i,p i^2/50
  let bill := edgeBill R m p
  have paid j : (∑ k,(bill k false j+bill k true j))≤allowance R p j/10 := by
    by_cases root : R.parent j=j
    · simp [bill,edgeBill,allowance,root]
    · exact per_child R m hp j (data j root)
  have one k t : energy A (f k t)≤H+∑ j,bill k t j := by
    have non v := ((draw_half R m hp k t).1.1 v).1
    have mono : energy A (f k t)≤energy (combined R m) (f k t) := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (sum_le_sum fun v _=>
        mul_le_mul_of_nonneg_right (physical u v) (non v)) (non u)
    rw [forest_energy] at mono
    have eq i := (draw_half R m hp k t).2 i
    change ∀ i,energy modelKernel (fun s=>f k t (i,s))=p i^2/50 at eq
    simp_rw [eq] at mono;exact mono
  have many := sum_le_sum (s:=univ) (fun k _=>add_le_add (one k false) (one k true))
  have charges := sum_le_sum (s:=univ) (fun j _=>paid j)
  have swap : (∑ j,∑ k,(bill k false j+bill k true j))=(∑ k,∑ j,bill k false j)+(∑ k,∑ j,bill k true j) := by rw [sum_comm];simp [sum_add_distrib]
  rw [swap] at charges;simp only [div_eq_mul_inv,←sum_mul] at charges
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at many
  have budget := forest_budget R p hp.1 top
  rw [hp.2] at budget
  have energyBound : (∑ k,(energy A (f k false)+energy A (f k true)))/10≤1/50 := by
    rw [sum_add_distrib]
    dsimp [H] at many;simp only [div_eq_mul_inv,←sum_mul] at many
    norm_num at many budget;linarith only [many,charges,budget]
  refine ⟨f,fun k t=>(draw_half R m hp k t).1,fun v=>?_,energyBound,?_⟩
  · have eq := draw_mean R m p v;exact eq.trans (by ring)
  · have lower (k : Fin 5) (t : Bool) : b≤energy A (f k t) := beta_le (forest_capacity p hp) (draw_half R m hp k t).1
    have le := sum_le_sum (s:=univ) (fun k _=>add_le_add (lower k false) (lower k true))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
    change b≤1/50;norm_num at le;linarith only [le,energyBound]

/-- Every arithmetic input about an interface is obtained from its independent rows and columns. -/
theorem centered_pentagon_forest (R : Rooting I) (m : I→Fin 5→Fin 32) {p : I→ℝ} (hp : capacities p)
    (top : ∀ i,p i≤p (R.root i)) (valid : ∀ i,R.parent i≠i → IndependentInterface (m i))
    (A : M (I×Fin 5)) (physical : ∀ u v,A u v≤combined R m u v) :
    let w (v : I×Fin 5) := p v.1/5
    ∃ f : Fin 5→Bool→V (I×Fin 5),(∀ k t,f k t∈halves w) ∧
      (∀ v,(∑ k,(f k false v+f k true v))/10=w v/2) ∧
      (∑ k,(energy A (f k false)+energy A (f k true)))/10≤1/50 ∧ beta A w≤1/50 :=
  forest_law R m hp top (fun i edge=>interface_bounds _ (admissible_bits _ (valid i edge))) A physical
end
end SparseHalfSuite.PentagonForest
#print axioms SparseHalfSuite.PentagonForest.mask_conditions
#print axioms SparseHalfSuite.PentagonForest.admissible_bits
#print axioms SparseHalfSuite.PentagonForest.forest_law
#print axioms SparseHalfSuite.PentagonForest.centered_pentagon_forest
