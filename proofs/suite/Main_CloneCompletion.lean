import Main_CutDomain
import R4_WeightedCut
open Finset R3Spectral
namespace SparseHalfSuite.DegreeReduction
open Minimum PathStructure Regular Cuts
noncomputable section

/-- Upper branch of the published finite, unweighted completion theorem. The
conclusion supplies an ordinary half on graphs of even order. -/
def DiscreteCompletion : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (E : I→I→Prop) [DecidableRel E], Symmetric E → Irreflexive E → TriangleFree E →
    Even (Fintype.card I) → ∀ s : Finset I,Independent E s →
    (∀ t,Independent E t → t.card≤s.card) →
    3/8≤value (uniform I) s → value (uniform I) s≤1/2 →
    ∃ h : Finset I,2*h.card=Fintype.card I ∧
      energy (matrixOf E) (shore (uniform I) h)≤value (uniform I) s*(1/2-value (uniform I) s)/2

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
theorem uniform_value (s : Finset I) : value (uniform I) s=(s.card:ℝ)/orderR I := by
  simp [value,uniform,div_eq_mul_inv]

omit [DecidableEq J] in
theorem subset_mass (φ : J→I) (u : V J) (s : Finset I) :
    value u (univ.filter (fun j=>φ j∈s))=value (push φ u) s := by
  have h := push_test φ u (fun i=>if i∈s then (1:ℝ) else 0)
  simpa [value,mul_ite,sum_filter,sum_ite_mem] using h.symm

theorem finite_completion [Nonempty J] (E : J→J→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) (ev : Even (Fintype.card J))
    (s : Finset J) (ind : Independent E s) (lo : 3/8≤value (uniform J) s)
    (hi : value (uniform J) s≤1/2) (input : DiscreteCompletion) :
    beta (matrixOf E) (uniform J)≤value (uniform J) s*(1/2-value (uniform J) s)/2 := by
  classical
  let sets := univ.filter (Independent E)
  have mem : s∈sets := mem_filter.mpr ⟨mem_univ _,ind⟩
  obtain ⟨r,rr,top⟩ := exists_max_image sets Finset.card ⟨s,mem⟩
  have stable := (mem_filter.mp rr).2
  have rp : 0<orderR J := by exact_mod_cast Fintype.card_pos
  have small : value (uniform J) s≤value (uniform J) r := by
    rw [uniform_value,uniform_value];exact div_le_div_of_nonneg_right (by exact_mod_cast top s mem) rp.le
  by_cases high : 1/2≤value (uniform J) r
  · have z := large_independent uniform_capacity r stable high
    exact z.trans (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
  · obtain ⟨h,hh,paid⟩ := input J E sy ir tf ev r stable
        (fun t it=>top t (mem_filter.mpr ⟨mem_univ _,it⟩)) (lo.trans small) (le_of_not_ge high)
    have half : shore (uniform J) h∈halves (uniform J) := by
      refine ⟨fun i=>?_,?_⟩
      · by_cases inside : i∈h <;> simp [shore,inside,uniform_capacity.1 i]
      · have hc : 2*(h.card:ℝ)=orderR J := by exact_mod_cast hh
        simpa only [shore,sum_ite_mem,univ_inter,value] using
          (show value (uniform J) h=1/2 by rw [uniform_value];apply (div_eq_iff rp.ne').mpr; linarith)
    have diff := mul_nonneg (sub_nonneg.mpr small)
      (show 0≤value (uniform J) r+value (uniform J) s-1/2 by linarith)
    have below := (beta_le uniform_capacity half).trans paid
    nlinarith only [below,diff]

theorem copies_push (p : I→ℕ) :
    push (fun j : R4Sphere.Copies p=>j.1) (uniform (R4Sphere.Copies p))=
    fun i=>(p i:ℝ)/(∑ j,(p j:ℝ)) := by
  funext i
  simp [push,uniform,orderR,R4Sphere.Copies,Fintype.sum_sigma,Fintype.card_sigma,div_eq_mul_inv]
  rw [sum_eq_single i]
  · simp
  · intro j _ ne;simp [ne]
  · simp

theorem cloned_completion (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) (p : I→ℕ) (has : ∃ i,0<p i)
    (ev : Even (∑ i,p i)) (s : Finset I) (ind : Independent E s) (input : DiscreteCompletion) :
    let w : V I := fun i=>(p i:ℝ)/(∑ j,(p j:ℝ))
    3/8≤value w s → value w s≤1/2 → beta (matrixOf E) w≤value w s*(1/2-value w s)/2 := by
  classical
  let J := R4Sphere.Copies p
  let φ (j : J) := j.1
  let F (i j : J) := E (φ i) (φ j)
  letI : DecidableRel F := fun _ _=>inferInstanceAs (Decidable (E _ _))
  obtain ⟨v,pv⟩ := has
  letI : Nonempty J := ⟨⟨v,⟨0,pv⟩⟩⟩
  let u := uniform J
  let t := univ.filter (fun j=>φ j∈s)
  have stable : Independent F t := fun i hi j hj=>ind _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
  have mass := subset_mass φ u s
  rw [copies_push] at mass
  have bill := ParityModel.complete_pullback φ (matrixOf E) (uniform_capacity (ι:=J))
  rw [copies_push] at bill
  have same : matrixOf F=(fun i j=>matrixOf E (φ i) (φ j)) := by
    funext i j;by_cases e : E (φ i) (φ j) <;> simp [F,matrixOf,e]
  dsimp only
  intro lo hi
  rw [←mass] at lo hi ⊢
  rw [←bill,←same]
  apply finite_completion F (fun _ _ h=>sy h) (fun i=>ir (φ i)) (fun i j k=>tf (φ i) (φ j) (φ k)) _ t stable lo hi input
  simpa [J,R4Sphere.Copies,Fintype.card_sigma] using ev
end
end SparseHalfSuite.DegreeReduction
#print axioms SparseHalfSuite.DegreeReduction.uniform_value
#print axioms SparseHalfSuite.DegreeReduction.subset_mass
#print axioms SparseHalfSuite.DegreeReduction.finite_completion
#print axioms SparseHalfSuite.DegreeReduction.copies_push
#print axioms SparseHalfSuite.DegreeReduction.cloned_completion
