import Cayley_Regular
import Main_PolicyOperator
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def pencil (A B : M I) (s : ℝ) (i j : I) := A i j-s*B i j

omit [DecidableEq I] in
theorem pencil_row (A B : M I) (s : ℝ) (v : V I) (i : I) :
    row (pencil A B s) v i=row A v i-s*row B v i := by
  unfold row pencil;simp only [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]

omit [DecidableEq I] in
theorem pencil_form (A B : M I) (s : ℝ) (u v : V I) :
    form (pencil A B s) u v=form A u v-s*form B u v := by
  unfold form;simp only [pencil_row,mul_sub,sum_sub_distrib,mul_sum]
  congr 1;apply sum_congr rfl;intro i _;ring

theorem dilate_form (A : M I) (s : ℝ) (u : V I) :
    form A (fun i=>s*u i) (fun i=>s*u i)=s^2*form A u u := by
  have e:=form_add_left A u u (fun i=>s*u i) s 0
  have f:=form_add_right A u u u s 0
  simp only [zero_mul,add_zero] at e f;rw [e,f];ring

omit [DecidableEq I] in
theorem form_continuous (A : M I) : Continuous (fun x : V I=>form A x x) := by
  unfold form row;fun_prop

/-- Minimize the generalized Rayleigh quotient on the compact mass sphere.  The
coordinate lower bound holds for both archived mass pencils whenever the mobility is at most one. -/
theorem rayleigh_minimum (A B : M I) (coercive : ∀ x : V I,∀ i,(x i)^2≤form B x x)
    (witness : ∃ x : V I,0<form B x x) :
    ∃ v : V I,form B v v=1 ∧ ∀ x : V I,form A v v*form B x x≤form A x x := by
  let sphere : Set (V I):={v | form B v v=1}
  have box : sphere=Set.Icc (fun _=>(-1:ℝ)) (fun _=>1) ∩ sphere := by
    ext x;constructor
    · intro hx;refine ⟨⟨fun i=>?_,fun i=>?_⟩,hx⟩
      all_goals have h:=coercive x i;change form B x x=1 at hx;rw [hx] at h;nlinarith only [h,sq_nonneg (x i+1),sq_nonneg (x i-1)]
    · exact fun h=>h.2
  have compact : IsCompact sphere := by
    rw [box];exact isCompact_Icc.inter_right (isClosed_eq (form_continuous B) continuous_const)
  have unit (u : V I) (pos : 0<form B u u) :
      form B (fun i=>(Real.sqrt (form B u u))⁻¹*u i) (fun i=>(Real.sqrt (form B u u))⁻¹*u i)=1 := by
    rw [dilate_form,inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  obtain ⟨w,wp⟩:=witness
  obtain ⟨v,hv,minimal⟩:=compact.exists_isMinOn ⟨_,unit w wp⟩ (form_continuous A).continuousOn
  refine ⟨v,hv,?_⟩;intro x
  by_cases pos : 0<form B x x
  · have cmp:=isMinOn_iff.mp minimal _ (unit x pos)
    change form A v v≤form A (fun i=>(Real.sqrt (form B x x))⁻¹*x i) _ at cmp
    rw [dilate_form,inv_pow,Real.sq_sqrt pos.le,inv_mul_eq_div] at cmp
    exact (le_div_iff₀ pos).mp cmp
  · have zero : x=0 := by
      funext i;have h:=coercive x i;change x i=0;nlinarith only [h,le_of_not_gt pos,sq_nonneg (x i)]
    subst x;simp [form,row]

theorem generalized_minimum (A B : M I) (sa : symm A) (sb : symm B)
    (coercive : ∀ x : V I,∀ i,(x i)^2≤form B x x)
    (witness : ∃ x : V I,0<form B x x) :
    ∃ (v : V I) (ev : ℝ),form B v v=1 ∧ (∀ i,row A v i=ev*row B v i) ∧ PSD (pencil A B ev) := by
  obtain ⟨v,unit,cmp⟩:=rayleigh_minimum A B coercive witness
  let t:=form A v v
  have ps : PSD (pencil A B t) := by intro x;rw [pencil_form];exact sub_nonneg.mpr (cmp x)
  have sy : symm (pencil A B t) := fun i j=>by unfold pencil;rw [sa i j,sb i j]
  have zero : form (pencil A B t) v v=0 := by rw [pencil_form,unit,mul_one];exact sub_self t
  have h:=Regular.psd_null sy ps zero
  refine ⟨v,t,unit,fun i=>?_,ps⟩
  have hi:=h i;rw [pencil_row] at hi;exact sub_eq_zero.mp hi
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.pencil_row
#print axioms SparseHalfSuite.ReplayBounds.pencil_form
#print axioms SparseHalfSuite.ReplayBounds.dilate_form
#print axioms SparseHalfSuite.ReplayBounds.form_continuous
#print axioms SparseHalfSuite.ReplayBounds.rayleigh_minimum
#print axioms SparseHalfSuite.ReplayBounds.generalized_minimum

