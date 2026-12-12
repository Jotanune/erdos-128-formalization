import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
namespace R3Spectral
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev V (ι : Type*) := ι → ℝ
abbrev M (ι : Type*) := ι → ι → ℝ
def row (H : M ι) (x : V ι) (i : ι) := ∑ j, H i j * x j
def form (H : M ι) (x y : V ι) := ∑ i, x i * row H y i
def PSD (H : M ι) := ∀ y, 0 ≤ form H y y
def symm (H : M ι) := ∀ i j, H i j = H j i
def diagShift (A : M ι) (d : V ι) (i j : ι) := A i j - if i=j then d i else 0

theorem form_add_right (H : M ι) (x u v : V ι) (a b : ℝ) :
    form H x (fun i => a*u i+b*v i)=a*form H x u+b*form H x v := by
  unfold form row
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_add_left (H : M ι) (u v x : V ι) (a b : ℝ) :
    form H (fun i => a*u i+b*v i) x=a*form H u x+b*form H v x := by
  unfold form
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem form_symm {H : M ι} (hs : symm H) (x y : V ι) : form H x y=form H y x := by
  unfold form row
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]
  ring

theorem firstOrder (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t*a+t^2*b ≤ 0) : a ≤ 0 := by
  by_contra! ha
  have hd : 0 < 2*(|b|+1) := by positivity
  let t := min 1 (a/(2*(|b|+1)))
  have ht : 0<t := lt_min (by norm_num) (div_pos ha hd)
  have he : t*(2*(|b|+1)) ≤ a := (le_div_iff₀ hd).mp (min_le_right _ _)
  have hb := mul_le_mul_of_nonneg_left (neg_abs_le b) ht.le
  have pos : 0<a+t*b := by linarith [abs_nonneg b]
  have low := mul_pos ht pos
  nlinarith [h t ht.le (min_le_left _ _)]

theorem simplex_stationary (H : M ι) (hs : symm H) (w : V ι) (hw : w∈stdSimplex ℝ ι) :
    ∃ v ∈ stdSimplex ℝ ι, form H w w ≤ form H v v ∧
       ∀ i, v i*(form H v v-row H v i)=0 := by
  classical
  have cont : Continuous (fun x : V ι => form H x x) := by
    unfold form row
    fun_prop
  obtain ⟨v,hv,hmax⟩ := (isCompact_stdSimplex ι).exists_isMaxOn ⟨w,hw⟩ cont.continuousOn
  have bounds (i : ι) : row H v i ≤ form H v v := by
    let e : V ι := fun j => if i=j then 1 else 0
    have mem : e∈stdSimplex ℝ ι := ite_eq_mem_stdSimplex ℝ i
    have mix (t : ℝ) (lo : 0≤t) (hi : t≤1) :
        (fun j => (1-t)*v j+t*e j)∈stdSimplex ℝ ι :=
      convex_stdSimplex ℝ ι hv mem (sub_nonneg.mpr hi) lo (by ring)
    have er : form H e v=row H v i := by classical simp [form,e]
    have re : form H v e=row H v i := (form_symm hs _ _).trans er
    have d := firstOrder (2*(row H v i-form H v v)) (form H v v-2*row H v i+form H e e) (by
      intro t lo hi
      have hh := (isMaxOn_iff.mp hmax) _ (mix t lo hi)
      change form H _ _ ≤ form H v v at hh
      rw [form_add_left,form_add_right,form_add_right,er,re] at hh
      linarith only [hh])
    linarith
  have vanish : ∑ i, v i*(form H v v-row H v i)=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hv.2,one_mul,form]
    ring
  exact ⟨v,hv,(isMaxOn_iff.mp hmax) _ hw,fun i => (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hv.1 j) (sub_nonneg.mpr (bounds j)))).mp vanish i (by simp)⟩

theorem row_shift (A : M ι) (d v : V ι) (i : ι) :
    row (diagShift A d) v i=row A v i-d i*v i := by
  simp [row,diagShift,sub_mul,Finset.sum_sub_distrib,ite_mul]

/-- A supplied weighted Rayleigh witness on each simplex face transfers to all
diagonal duals. The maximizing face and its stationarity are derived here. -/
theorem transfer (A : M ι) (sym : symm A) (c : ℝ)
    (ray : ∀ v ∈ stdSimplex ℝ ι, ∃ z : V ι, (∑ i, v i*(z i)^2)=1 ∧
       form A (fun i => v i*z i) (fun i => v i*z i)+(∑ i, v i*row A v i*(z i)^2)≤c)
    (w : V ι) (hw : w∈stdSimplex ℝ ι) (d : V ι)
    (dual : ∀ y : V ι, 0≤form A y y+∑ i, d i*(y i)^2) :
    form (diagShift A d) w w≤c := by
  have hs : symm (diagShift A d) := by
    intro i j
    by_cases h : i=j
    · subst j; rfl
    · simp [diagShift,h,Ne.symm h,sym i j]
  obtain ⟨v,hv,up,station⟩ := simplex_stationary _ hs w hw
  obtain ⟨z,mass,cheap⟩ := ray v hv
  have id : (∑ i, v i*row A v i*(z i)^2) =
      form (diagShift A d) v v + ∑ i,d i*(v i*z i)^2 := by
    calc
      _ = ∑ i,(form (diagShift A d) v v*(v i*(z i)^2)+d i*(v i*z i)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        have eq := station i
        rw [row_shift] at eq
        linear_combination -(z i)^2 * eq
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,mass,mul_one]
  rw [id] at cheap
  linarith only [cheap,dual (fun i => v i*z i),up]
#print axioms transfer
end R3Spectral
