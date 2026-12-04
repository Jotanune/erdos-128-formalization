import Cayley_OctagonIntegers
open Finset R3Spectral
namespace SparseHalfSuite.Octagon
open Regular
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem normalized_octagon (A : M I) (N : I→Finset I) (rows : ∀ z : V I,∀ i,row A z i=∑ j∈N i,z j)
    (F : I→ℂ) (i0 : I) (origin : F i0=1) (unity : ∀ i,F i^8=1) (ev : ℝ)
    (least : PSD (diagShift A (fun _=>ev))) (irr : ∀ q : ℚ,ev≠(q:ℝ))
    (mode : ∀ i,(∑ j∈N i,F j)=(ev:ℂ)*F i) :
    ∃ (θ : I→Fin 8) (a b : ℤ),(∀ i,vertex (θ i)=F i) ∧ 0<b ∧ ev=(a:ℝ)-b*Real.sqrt 2 := by
  classical
  let θ (i : I) := (eighth_values (F i) (unity i)).choose
  have lab (i : I) : vertex (θ i)=F i := (eighth_values (F i) (unity i)).choose_spec.symm
  have atRoot := mode i0
  rw [origin,mul_one] at atRoot
  have sum : (∑ i∈N i0,vertex (θ i))=(ev:ℂ) := by simpa only [lab] using atRoot
  obtain ⟨a,k,eq⟩ := scalar_integral _ θ sum
  let b := -k
  have normal : ev=(a:ℝ)-b*Real.sqrt 2 := by dsimp [b];push_cast;linarith
  have signedMode (i : I) : (∑ j∈N i,vertex (θ j))=(((a:ℝ)-b*Real.sqrt 2:ℝ):ℂ)*vertex (θ i) := by
    simpa only [lab,←normal] using mode i
  let y (i : I) := ((vertex (θ i))^3).re
  let con : ℝ := a+b*Real.sqrt 2
  have rowY i : row A y i=con*y i := by
    have h := congrArg Complex.re (eigen_conjugate N θ a b signedMode i)
    rw [rows];simpa [y,con,Complex.mul_re] using h
  have unit : y i0=1 := by simp [y,lab,origin]
  have pos : 0<∑ i,(y i)^2 := by
    have lower := single_le_sum (s:=univ) (f:=fun i=>(y i)^2) (fun i _=>sq_nonneg _) (mem_univ i0)
    change (y i0)^2≤∑ j,(y j)^2 at lower
    rw [unit] at lower;linarith
  have pay := least y
  rw [shift_energy] at pay
  have energy : form A y y=con*∑ i,(y i)^2 := by
    unfold form;rw [mul_sum];apply sum_congr rfl;intro i _;rw [rowY];ring
  rw [energy,←sub_mul] at pay
  have higher := nonneg_of_mul_nonneg_left pay pos
  have rootPos : 0<Real.sqrt 2 := by positivity
  have bp : 0<b := by
    by_contra! h
    rcases h.lt_or_eq with negative|zero
    · have nb : (b:ℝ)<0 := by exact_mod_cast negative
      have debt := mul_neg_of_neg_of_pos nb rootPos
      dsimp [con] at higher;linarith only [normal,higher,debt]
    · apply irr (a:ℚ);rw [normal,zero];simp
  exact ⟨θ,a,b,lab,bp,normal⟩
end
end SparseHalfSuite.Octagon
#print axioms SparseHalfSuite.Octagon.normalized_octagon
