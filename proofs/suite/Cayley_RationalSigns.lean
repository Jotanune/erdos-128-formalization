import Cayley_OddTransform
open Finset R3Spectral
namespace SparseHalfSuite.OddTransform
noncomputable section

def positivePhase (z : ℂ) := 0<z.re ∨ z.re=0 ∧ 0<z.im
instance (z : ℂ) : Decidable (positivePhase z) := Classical.propDecidable _
def orient (z : ℂ) : ℝ := if positivePhase z then 1 else -1

theorem antipodal {z : ℂ} (nz : z≠0) : orient (-z)= -orient z := by
  have negation : positivePhase (-z) ↔ ¬positivePhase z := by
    simp only [positivePhase,Complex.neg_re,Complex.neg_im]
    by_cases hr : z.re=0
    · have hi : z.im≠0 := fun h=>nz (Complex.ext hr h)
      rcases lt_or_gt_of_ne hi with h|h <;> simp [hr,h,not_lt_of_ge h.le,not_lt_of_ge (le_of_lt h)]
    · rcases lt_or_gt_of_ne hr with h|h <;> simp [hr,h,not_lt_of_ge h.le]
  by_cases side : positivePhase z <;> simp [orient,negation,side]

theorem real_signed_from_modes {I : Type} [Fintype I] (N : I→Finset I) (F : I→ℂ)
    (q : ℚ) (h : ℕ) (pos : 0<h) (unity : ∀ i,F i^(2*h)=1)
    (modes : ∀ j<h,∀ i,(∑ k∈N i,F k^(2*j+1))=(q:ℂ)*F i^(2*j+1)) :
    ∀ i,(∑ k∈N i,orient (F k))=(q:ℝ)*orient (F i) := by
  classical
  let S := univ.image F ∪ univ.image (fun i=> -F i)
  have member (r : ℂ) : r∈S ↔ (∃ i,F i=r) ∨ ∃ i,-F i=r := by simp [S]
  have rangeF i : F i∈S := (member _).mpr (Or.inl ⟨i,rfl⟩)
  have roots r (hr : r∈S) : r^(2*h)=1 := by
    rcases (member _).mp hr with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact unity i
    · simpa only [Even.neg_pow (show Even (2*h) from ⟨h,by omega⟩)] using unity i
  have nz r (hr : r∈S) : r≠0 := by
    rintro rfl
    have := roots _ hr
    rw [zero_pow (by omega : 2*h≠0)] at this;norm_num at this
  have closed r (hr : r∈S) : -r∈S := by
    apply (member _).mpr
    rcases (member _).mp hr with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
    · exact Or.inl ⟨i,(neg_neg _).symm⟩
  let B (r : ℂ) : ℂ := (orient r:ℂ)
  have odd r (hr : r∈S) : B (-r)= -B r := by simp [B,antipodal (nz r hr)]
  intro i
  have signed := odd_mode N F q h pos S B roots nz closed odd rangeF modes i
  change (∑ k∈N i,((orient (F k):ℝ):ℂ))=(q:ℂ)*((orient (F i):ℝ):ℂ) at signed
  exact_mod_cast signed

theorem real_signed_mode {I : Type} [Fintype I] (N : I→Finset I) (F : I→ℂ)
    (q : ℚ) (mode : ∀ i,(∑ k∈N i,F k)=(q:ℂ)*F i) (h : ℕ) (pos : 0<h)
    (unity : ∀ i,F i^(2*h)=1) (action : ∀ j<h,∃ σ : ℂ→+*ℂ,∀ i,σ (F i)=F i^(2*j+1)) :
    ∀ i,(∑ k∈N i,orient (F k))=(q:ℝ)*orient (F i) := by
  apply real_signed_from_modes N F q h pos unity
  intro j hj
  obtain ⟨σ,act⟩ := action j hj
  exact conjugate_mode N F q mode (2*j+1) σ act

theorem rational_bisection {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : M I) (sym : symm A) (N : I→Finset I) (rows : ∀ z : V I,∀ i,row A z i=∑ k∈N i,z k)
    (d : ℕ) (reg : ∀ i,(N i).card=d) (q : ℚ) (neg : (q:ℝ)<0)
    (least : PSD (diagShift A (fun _=>(q:ℝ)))) (F : I→ℂ)
    (mode : ∀ i,(∑ k∈N i,F k)=(q:ℂ)*F i) (h : ℕ) (pos : 0<h)
    (unity : ∀ i,F i^(2*h)=1) (action : ∀ j<h,∃ σ : ℂ→+*ℂ,∀ i,σ (F i)=F i^(2*j+1)) :
    beta A (Regular.uniform I)=((d:ℝ)+(q:ℝ))/(8*Regular.orderR I) := by
  apply (Regular.bisection sym (Nat.cast_nonneg d) neg (fun i=>by simp [rows,reg]) least).2.mpr
  refine ⟨fun i=>orient (F i),fun i=>?_,fun i=>(rows _ _).trans (real_signed_mode N F q mode h pos unity action i)⟩
  by_cases side : positivePhase (F i) <;> simp [orient,side]

/-- On a graph with integral entries an eigenvalue admitting a sign mode is an integer. -/
theorem signed_integer {I : Type} (N : I→Finset I) (z : I→ℝ) (s : ∀ i,z i=1 ∨ z i= -1)
    {ev : ℝ} (eig : ∀ i,(∑ j∈N i,z j)=ev*z i) (i : I) : ∃ k : ℤ,ev=(k:ℝ) := by
  classical
  let d (j : I) : ℤ := if z j=1 then 1 else -1
  have rep j : (d j:ℝ)=z j := by rcases s j with h|h <;> norm_num [d,h]
  refine ⟨(∑ j∈N i,d j)*d i,?_⟩
  push_cast
  simp only [rep,eig]
  rcases s i with sign|sign <;> simp [sign]

end
end SparseHalfSuite.OddTransform
#print axioms SparseHalfSuite.OddTransform.antipodal
#print axioms SparseHalfSuite.OddTransform.real_signed_from_modes
#print axioms SparseHalfSuite.OddTransform.real_signed_mode
#print axioms SparseHalfSuite.OddTransform.rational_bisection
#print axioms SparseHalfSuite.OddTransform.signed_integer
