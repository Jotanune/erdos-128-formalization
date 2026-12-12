import Rigidity_WindowPresentation

open Finset Filter Topology R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure Regular DegreeReduction Cuts
noncomputable section
variable {k : ℕ}

def editMatrix {I : Type} (A : M I) (c : I → Fin k) (H : M (Fin k)) : M I :=
  fun i j => |A i j-H (c i) (c j)|

/-- Finite edit stability in the normalization of Definition 4.1 of Norin and
Yepremyan. The energy of the disagreement matrix counts unordered edits once.
Only the even-order instance of the published theorem is required. -/
def DiscreteEditAt (H : M (Fin k)) (η : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (E : I → I → Prop) [DecidableRel E],
    Symmetric E → Irreflexive E → TriangleFree E → Even (Fintype.card I) → ∀ c : I → Fin k,
    (∀ a, |push c (uniform I) a - 1/(k:ℝ)| ≤ η) →
    energy (editMatrix (matrixOf E) c H) (uniform I) ≤ η →
    ∃ h : Finset I, 2*h.card=Fintype.card I ∧ energy (matrixOf E) (shore (uniform I) h)≤1/50

theorem finite_sparse_half {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (A : M I)
    (h : Finset I) (card : 2*h.card=Fintype.card I) (paid : energy A (shore (uniform I) h)≤1/50) :
    beta A (uniform I)≤1/50 := by
  have pos : 0<orderR I := by exact_mod_cast Fintype.card_pos
  apply (beta_le uniform_capacity _).trans paid
  refine ⟨fun i => ?_,?_⟩
  · by_cases inside : i ∈ h <;> simp [shore,inside,uniform_capacity.1 i]
  · have hc : 2*(h.card:ℝ)=orderR I := by exact_mod_cast card
    simpa only [shore,sum_ite_mem,univ_inter,value] using
      (show value (uniform I) h=1/2 by rw [uniform_value];apply (div_eq_iff pos.ne').mpr;linarith)

theorem push_comp {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (φ : I → J)
    (c : J → Fin k) (w : V I) : push (c ∘ φ) w = push c (push φ w) := by
  funext a
  simpa [push,mul_ite,Function.comp_def] using (push_test φ w (fun j => if c j=a then (1:ℝ) else 0)).symm

theorem edit_clones {I : Type} [Fintype I] [DecidableEq I] (E : I → I → Prop) [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (c : I → Fin k) (p : I → ℕ)
    (has : ∃ i, 0<p i) (even : Even (∑ i,p i)) {H : M (Fin k)} {η : ℝ} (input : DiscreteEditAt H η) :
    let w : V I := fun i => (p i:ℝ)/(∑ j,(p j:ℝ))
    (∀ a, |push c w a-1/(k:ℝ)|≤η) → energy (editMatrix (matrixOf E) c H) w ≤ η →
      beta (matrixOf E) w≤1/50 := by
  classical
  intro w sizes edits
  let J := R4Sphere.Copies p
  let φ (j : J) := j.1
  let F (i j : J) := E (φ i) (φ j)
  letI : DecidableRel F := fun _ _=>inferInstanceAs (Decidable (E _ _))
  obtain ⟨v,pv⟩ := has
  letI : Nonempty J := ⟨⟨v,⟨0,pv⟩⟩⟩
  have masses : push φ (uniform J)=w := copies_push p
  have order : Even (Fintype.card J) := by simpa [J,R4Sphere.Copies,Fintype.card_sigma] using even
  have bill := push_energy φ (editMatrix (matrixOf E) c H) (uniform J)
  rw [masses] at bill
  obtain ⟨S,half,paid⟩ := input J F (fun _ _ h => sy h) (fun j => ir (φ j)) (fun i j l => tf (φ i) (φ j) (φ l))
    order (c ∘ φ) (by rw [push_comp,masses];exact sizes) (bill.symm.le.trans edits)
  have both := ParityModel.complete_pullback φ (matrixOf E) (uniform_capacity (ι := J))
  rw [masses] at both
  rw [← both]
  exact finite_sparse_half (matrixOf F) S half paid

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_sparse_half
#print axioms SparseHalfSuite.Graphon.push_comp
#print axioms SparseHalfSuite.Graphon.edit_clones

