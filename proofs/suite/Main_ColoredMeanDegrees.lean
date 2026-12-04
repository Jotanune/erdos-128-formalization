import Main_ColoredCostBounds
import Main_CutMoments
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem cut_degree_prices (A : M I) (sy : symm A) (diag : ∀ i,A i i=0)
    (w : V I) (hw : capacities w) (S : Finset I) (minimum : ∀ U,insideCost A w S≤ insideCost A w U)
    {α : ℝ} (degree : ∀ i,0<w i → row A w i≤α):
    let X:=shore w S
    let Y:=shore w Sᶜ
    let y:=∑ i,Y i
    2*energy A Y≤form A Y X ∧ 2*energy A Y+form A Y X≤α*y:=by
  intro X Y y
  have split (i : I) : row A w i=row A X i+row A Y i:=by
    simp only [row,←sum_add_distrib]
    apply sum_congr rfl;intro j _
    by_cases h : j∈S <;> simp [X,Y,shore,h]
  have bounds (i : I): Y i*row A Y i≤Y i*row A X i ∧
      Y i*row A Y i+Y i*row A X i≤Y i*α:=by
    have non:=shore_nonneg hw Sᶜ i
    by_cases active:0<Y i
    · have h:i∉S:=by intro inside;simp [Y,shore,inside] at active
      have wp:0<w i:=by simpa [Y,shore,h] using active
      have swap:=mincut_crossing sy (diag i) h wp minimum
      have cap:=degree i wp
      simp only [split i] at swap cap
      exact ⟨mul_le_mul_of_nonneg_left (by linarith only [swap]) non,
        by rw [←mul_add];apply mul_le_mul_of_nonneg_left _ non;linarith only [cap]⟩
    · have eq:Y i=0:=le_antisymm (le_of_not_gt active) non
      simp [eq]
  have edge : 2*energy A Y=form A Y Y:=by unfold energy R4Rounding.cost;ring
  rw [edge];unfold form
  refine ⟨sum_le_sum (fun i _=>(bounds i).1),?_⟩
  rw [←sum_add_distrib]
  calc
    _ ≤∑ i,Y i*α:=sum_le_sum (fun i _=>(bounds i).2)
    _ =α*y:=by rw [←sum_mul,mul_comm]

theorem normalized_degree_prices {x y j C α : ℝ} (xp : 0<x) (yp : 0<y)
    (flip : 2*j≤C) (degree : 2*j+C≤α*y):
    2*j/y^2≤(x/y)*(C/(x*y)) ∧ 2*j/y^2+(x/y)*(C/(x*y))≤α/y:=by
  have eq:(x/y)*(C/(x*y))=C/y^2:=by field_simp;ring
  rw [eq,←add_div]
  refine ⟨div_le_div_of_nonneg_right flip (sq_nonneg _),?_⟩
  apply (div_le_div_iff₀ (pow_pos yp 2) yp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right degree yp.le]

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.cut_degree_prices
#print axioms SparseHalfSuite.ColoredCuts.normalized_degree_prices
