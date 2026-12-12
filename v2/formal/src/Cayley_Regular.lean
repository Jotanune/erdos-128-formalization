import Main_Core
open Finset R3Spectral
namespace SparseHalfSuite.Regular
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem psd_null {H : M ι} (sym : symm H) (ps : PSD H) {y : V ι}
    (eq : form H y y = 0) : ∀ i,row H y i=0 := by
  intro i
  have hh (t : ℝ) : 0 ≤ 2*t*row H y i+t^2*form H (atom i) (atom i) := by
    have q := ps (fun j => 1*y j+t*atom i j)
    rw [form_add_left,form_add_right,form_add_right,eq,form_symm sym y (atom i),
      atom_row] at q
    linarith only [q]
  have h₁ := firstOrder (-2*row H y i) (-form H (atom i) (atom i))
    (fun t _ _ => by linarith only [hh t])
  have h₂ := firstOrder (2*row H y i) (-form H (atom i) (atom i))
    (fun t _ _ => by nlinarith only [hh (-t)])
  linarith

theorem shift_energy (A : M ι) (ev : ℝ) (y : V ι) :
    form (diagShift A (fun _=>ev)) y y = form A y y - ev*∑ i,(y i)^2 := by
  unfold form
  simp only [row_shift,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem spectral_equality {A : M ι} (hs : symm A) {ev : ℝ}
    (ps : PSD (diagShift A (fun _=>ev))) (y : V ι) :
    form A y y = ev*∑ i,(y i)^2 ↔ ∀ i,row A y i=ev*y i := by
  constructor
  · intro h
    have sy : symm (diagShift A (fun _=>ev)) := fun i j => by
      by_cases e : i=j
      · subst j; rfl
      · simp [diagShift,e,Ne.symm e,hs i j]
    have eq := psd_null sy ps (show form (diagShift A (fun _=>ev)) y y=0 by rw [shift_energy,h];ring)
    intro i
    simpa [row_shift,sub_eq_zero] using eq i
  · intro h
    simp only [form,h,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring

variable [Nonempty ι]
abbrev orderR (ι : Type) [Fintype ι] := (Fintype.card ι : ℝ)
def uniform (ι : Type) [Fintype ι] : V ι := fun _ => 1/orderR ι
omit [DecidableEq ι] in
theorem uniform_capacity : capacities (uniform ι) := by
  have hp : 0<orderR ι := by exact_mod_cast Fintype.card_pos
  exact ⟨fun _ => by dsimp [uniform]; positivity,by simp [uniform, ← Nat.cast_smul_eq_nsmul ℝ]⟩

theorem corner_energy {A : M ι} (hs : symm A) {d : ℝ} (reg : ∀ i,row A (fun _=>1) i=d)
    {y : V ι} (bal : ∑ i,y i=0) :
    energy A (fun i => (1+y i)/(2*orderR ι)) =
      d/(8*orderR ι)+form A y y/(8*(orderR ι)^2) := by
  let c := (2*orderR ι)⁻¹
  have hp : 0<orderR ι := by exact_mod_cast Fintype.card_pos
  have b : form A y (fun _=>1)=0 := by simp [form,reg,←Finset.sum_mul,bal]
  have r : energy A (fun _=>1)=orderR ι *d/2 := by simp [energy,R4Rounding.cost,form,reg,orderR]
  have h := R4Rounding.splitCost A hs (fun _=>1) y c c
  rw [form_symm hs _ y,b] at h
  change energy A (fun i=>c*1+c*y i)=c^2*energy A (fun _=>1)+c^2*energy A y+c*c*0 at h
  rw [r] at h
  rw [show (fun i=>(1+y i)/(2*orderR ι)) = (fun i=>c*1+c*y i) from
    funext fun i=>by dsimp [c]; ring]
  rw [h];unfold energy R4Rounding.cost;dsimp [c];field_simp;ring

omit [Nonempty ι] in
theorem cube_lower {A : M ι} {ev : ℝ} (neg : ev<0)
    (ps : PSD (diagShift A (fun _=>ev))) (y : V ι) (box : ∀ i,-1≤y i ∧ y i≤1) :
    ev*orderR ι ≤ form A y y ∧
    (form A y y=ev*orderR ι →
      form A y y=ev*∑ i,(y i)^2 ∧ ∀ i, y i=1 ∨ y i= -1) := by
  have yi i : (y i)^2≤1 := by
    obtain ⟨hl,hh⟩ := box i
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0≤1+y i by linarith)]
  have sum : ∑ i,(y i)^2 ≤ orderR ι := by simpa [orderR] using sum_le_sum (s:=univ) (fun i _=>yi i)
  have t := ps y
  rw [shift_energy] at t
  have h := mul_le_mul_of_nonpos_left sum neg.le
  refine ⟨by linarith,?_⟩
  intro eq
  have eqs : ∑ i,(y i)^2=orderR ι := by
    by_contra ne
    have := mul_lt_mul_of_neg_left (lt_of_le_of_ne sum ne) neg
    linarith
  refine ⟨by rw [eq,eqs],fun i=>?_⟩
  have z : ∑ i,(1-(y i)^2)=0 := by simp [Finset.sum_sub_distrib,eqs,orderR]
  have zi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>sub_nonneg.mpr (yi j))).mp z i (mem_univ i)
  have fi : (y i-1)*(y i+1)=0 := by nlinarith
  rcases mul_eq_zero.mp fi with h|h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.psd_null
#print axioms SparseHalfSuite.Regular.shift_energy
#print axioms SparseHalfSuite.Regular.spectral_equality
#print axioms SparseHalfSuite.Regular.uniform_capacity
#print axioms SparseHalfSuite.Regular.corner_energy
#print axioms SparseHalfSuite.Regular.cube_lower
