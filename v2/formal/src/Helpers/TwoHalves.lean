import Helpers.Complement

namespace L128.Helpers
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Universal Universal.Fill
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {w X Y : V → ℝ} {A : Bool → V → ℝ} {b d : ℝ}

/-- Withdraw from one of two independent subweights. They may overlap. -/
theorem two_halves (hw : Normalized w)
    (hb : 0 < b) (hi : b ≤ Bound23.beta G w)
    (hy : ∀ i,0 ≤ Y i) (hp : ∀ i,X i+Y i=w i)
    (ha : ∀ j i,0 ≤ A j i) (ha' : ∀ i,A true i+A false i=X i)
    (hz : ∀ j,energy G (A j) = 0)
    (hm : ∑ i,X i=(1+d)/2) (hd : 0 ≤ d) :
    let x := 2*energy G X
    let y := 2*energy G Y
    let ρ := 2*energy G w
    d<1 ∧ 2*b*(1+d)/(1-d) ≤ x ∧ 4*b*d^2/(1-d) ≤ d*(x-2*b) ∧
      d*(x-2*b) ≤ y-2*b+(ρ-4*b)*d := by
  have ce : NoCheapHalf G w b :=
    (noCheapHalf_iff_not_hasCheapHalf G w b).mpr
      (fun h=>hi.not_gt ((Bound23.strict_iff G hw b).mpr h))
  have hs : Subweight w X := fun i=>by
    constructor <;> linarith only [ha true i,ha false i,ha' i,hp i,hy i]
  have hsub (j : Bool) : Subweight X (A j) := by
    intro i
    refine ⟨ha j i,?_⟩
    cases j <;> linarith only [ha true i,ha false i,ha' i]
  let a := fun j=>∑ i,A j i
  have hs' : a true+a false=(1+d)/2 := by
    unfold a
    rw [←sum_add_distrib,←hm]
    exact sum_congr rfl fun i _=>ha' i
  have hl (j : Bool) : a j<1/2 :=
    Price.independent_mass ce hb hs (hsub j) (hz j) rfl
  have hu : d<1 := by linarith only [hl true,hl false,hs']
  have hu' : 0<1-d := sub_pos.mpr hu
  have hd' : 0<1+d := by linarith only [hd]
  have hc (j : Bool) : d/2 < a j := by
    cases j <;> linarith only [hl true,hl false,hs']
  have hn (j : Bool) : 0 < a j := by linarith only [hc j,hd]
  let μ:=fun j=>2*a j/(1+d)
  let r:=fun j=>d/2/a j
  let F:=fun j i=>r j*A j i
  have hμ : Normalized μ := by
    constructor
    · exact fun j=>div_nonneg (mul_pos (by norm_num) (hn j)).le hd'.le
    rw [Fintype.sum_bool]
    unfold μ
    rw [←add_div,div_eq_iff hd'.ne']
    linarith only [hs']
  have hb₁ (j : Bool) : Subweight X (F j) := by
    have hr : r j ≤ 1 := (div_le_one (hn j)).mpr (hc j).le
    intro i
    exact ⟨mul_nonneg (div_nonneg (by positivity) (hn j).le) (ha j i),
      (mul_le_of_le_one_left (ha j i) hr).trans (hsub j i).2⟩
  have hf (j : Bool) : ∑ i,F j i=d/2 := by
    simp only [F,←mul_sum]
    exact div_mul_cancel₀ _ (hn j).ne'
  have he (j : Bool) (i : V) : μ j*F j i=d/(1+d)*A j i := by
    have hh:=hn j
    unfold μ F r
    field_simp
    ring
  have me (i : V) : lawMean μ (fun t=>F t i)=d/(1+d)*X i := by
    rw [lawMean,Fintype.sum_bool,he,he,←mul_add,ha']
  have hh:=complementary ce hw hy hp hm hd hμ hb₁ hf me
  have hzero (j : Bool) : energy G (F j)=0 := by
    simp only [F,energy_scale,hz,mul_zero]
  dsimp only at hh ⊢
  simp only [hzero,mul_zero,lawMean_const hμ,add_zero] at hh
  refine ⟨hu,(div_le_iff₀ hu').mpr (by linarith only [hh.1]),?_,by linarith only [hh.2]⟩
  rw [div_le_iff₀ hu']
  linarith only [mul_le_mul_of_nonneg_left hh.1 hd]

end
end L128.Helpers
#check L128.Helpers.two_halves
#print axioms L128.Helpers.two_halves
