import Main_MinCut
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem shore_decomposition (w : V I) (s : Finset I) : (fun i=>shore w s i+shore w sᶜ i)=w := by
  funext i;by_cases mem : i∈s <;> simp [shore,mem]

theorem shore_nonneg {w : V I} (hw : capacities w) (s : Finset I) (i : I) : 0≤shore w s i := by
  by_cases mem : i∈s <;> simp [shore,mem,hw.1 i]

theorem priced_moments (A : M I) (sy : symm A) {w : V I} (hw : capacities w) (s : Finset I)
    {x y : ℝ} (mx : ∑ i,shore w s i=x) (my : ∑ i,shore w sᶜ i=y) (xp : 0<x) (yp : 0<y) :
    let j := energy A (shore w sᶜ)
    let cut := energy A w-insideCost A w s
    let d i := row A (shore w sᶜ) i/y
    let W i := row A (shore w s) i/x
    let law i := shore w sᶜ i/y
    x+y=1 ∧ 0<x*y ∧ capacities law ∧ (∑ i,law i*d i)=2*j/y^2 ∧ (∑ i,law i*W i)=cut/(x*y) := by
  have split := R4Rounding.splitCost A sy (shore w s) (shore w sᶜ) 1 1
  simp only [one_mul,one_pow,mul_one,shore_decomposition] at split
  have cross : energy A w-insideCost A w s=form A (shore w sᶜ) (shore w s) := by
    rw [form_symm sy];unfold insideCost energy;linarith
  have total := sum_congr (s₁:=univ) rfl (fun i _=>congrFun (shore_decomposition w s) i)
  simp only [sum_add_distrib,mx,my,hw.2] at total
  have rescale (v z : V I) (a b : ℝ) :
      (∑ i,(v i/a)*(z i/b))=(∑ i,v i*z i)/(a*b) := by
    calc
      _ = ∑ i,(v i*z i)/(a*b) := sum_congr rfl (fun i _=>div_mul_div_comm _ _ _ _)
      _ = _ := by simp only [div_eq_mul_inv,←sum_mul]
  refine ⟨total,mul_pos xp yp,⟨fun i=>div_nonneg (shore_nonneg hw _ i) yp.le,?_⟩,?_,?_⟩
  · simp only [div_eq_mul_inv,←sum_mul,my,mul_inv_cancel₀ yp.ne']
  · dsimp only;rw [rescale];unfold energy R4Rounding.cost form;ring
  · dsimp only;rw [rescale,cross,mul_comm x y];rfl

theorem support_guard (A : M I) (sy : symm A) (diag : ∀ i,A i i=0)
    (w : V I) (s : Finset I) (minimal : ∀ t,insideCost A w s≤ insideCost A w t)
    {x y : ℝ} (xp : 0<x) (yp : 0<y) (i : I) (sampled : 0<shore w sᶜ i/y) :
    y*(row A (shore w sᶜ) i/y)≤x*(row A (shore w s) i/x) := by
  have pos := (div_pos_iff_of_pos_right yp).mp sampled
  have mem : i∉s := by intro h;simp [shore,h] at pos
  have wi : 0<w i := by simpa [shore,mem] using pos
  have h := mincut_crossing sy (diag i) mem wi minimal
  have split : row A w i=row A (shore w s) i+row A (shore w sᶜ) i := by
    conv_lhs => rw [←shore_decomposition w s]
    simp [row,mul_add,sum_add_distrib]
  field_simp [xp.ne',yp.ne'];linarith

theorem proportional_shore (A : M I) (sy : symm A) {w : V I} (hw : capacities w)
    (s : Finset I) {y T : ℝ} (mass : ∑ i,shore w s i=y) (big : 1/2≤y) (bad : T≤beta A w) :
    4*T*y^2≤energy A (shore w s) := by
  let k := (2*y)⁻¹
  have yp : 0<y := by linarith
  have k0 : 0≤k := inv_nonneg.mpr (by positivity)
  have k1 : k≤1 := inv_le_one_of_one_le₀ (by linarith)
  have half : (fun i=>k*shore w s i)∈halves w := by
    refine ⟨fun i=>⟨mul_nonneg k0 (shore_nonneg hw _ i),?_⟩,?_⟩
    · apply (mul_le_of_le_one_left (shore_nonneg hw _ i) k1).trans
      by_cases mem : i∈s <;> simp [shore,mem,hw.1 i]
    · rw [←mul_sum,mass];dsimp [k];field_simp;ring
  have payment := bad.trans (beta_le hw half)
  have eq := R4Rounding.splitCost A sy (shore w s) (fun _=>0) k 0
  simp only [zero_mul,add_zero,zero_pow (by decide : 2≠0),mul_zero] at eq
  change energy A (fun i=>k*shore w s i)=k^2*energy A (shore w s) at eq
  rw [eq] at payment
  dsimp [k] at payment
  have bound : T≤energy A (shore w s)/(2*y)^2 := by
    calc
      T ≤ _ := payment
      _ = _ := by field_simp
  have p := (le_div_iff₀ (show 0<(2*y)^2 by positivity)).mp bound
  linarith only [p]

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.shore_decomposition
#print axioms SparseHalfSuite.Cuts.shore_nonneg
#print axioms SparseHalfSuite.Cuts.priced_moments
#print axioms SparseHalfSuite.Cuts.support_guard
#print axioms SparseHalfSuite.Cuts.proportional_shore
