import Main_IntervalPivot
open Finset R3Spectral SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem box_positive (a : Box) {x : ℝ} (h : Encloses a x) (lo : 0<a.lo) : 0<x := by
  apply pos_of_mul_pos_left (b:=scale) _ scale_pos.le
  exact lt_of_lt_of_le (by exact_mod_cast lo) h.1

theorem box_strict_below {a b : Box} {x y : ℝ} (ax : Encloses a x) (byy : Encloses b y)
    (lt : a.hi<b.lo) : x<y := by
  exact lt_of_mul_lt_mul_right (ax.2.trans_lt ((show (a.hi:ℝ)<b.lo by exact_mod_cast lt).trans_le byy.1)) scale_pos.le

theorem endpoint_time (f d cap : Box) (x v w : ℝ) (fx : Encloses f x) (dv : Encloses d v)
    (wc : Encloses cap w) (nz : d.avoidZero=true) :
    let high := decide (0<d.lo)
    let target := if high then w else 0
    let time := (if high then cap.sub f else f.neg).div d
    let τ := (target-x)/v
    Encloses time τ ∧ x+τ*v=target ∧ (high=true ↔ 0<v) ∧ (high=false ↔ v<0) := by
  intro high target time τ
  have vn := exclude_zero dv nz
  have sides := pivot_sign dv nz
  have enc : Encloses time τ := by
    by_cases h : 0<d.lo
    · simpa only [time,τ,target,high,h,decide_true,if_true] using quotient (difference wc fx) dv nz
    · simpa only [time,τ,target,high,h,decide_false,Bool.false_eq_true,if_false,zero_sub] using quotient (negated fx) dv nz
  exact ⟨enc,by dsimp only [τ];field_simp,
    by simpa only [high,decide_eq_true_eq] using sides.2,by simp [high,sides.2,le_iff_lt_or_eq,vn]⟩

/-- On a segment starting in the relative interior, a feasible endpoint touching a wall
has the first positive hitting time on its ray. -/
theorem first_impact {I : Type} (w f h : I→ℝ) (j : I) {τ : ℝ}
    (start : ∀ i,0<f i ∧ f i<w i) (endBox : ∀ i,0≤f i+τ*h i ∧ f i+τ*h i≤w i)
    (hit : (0<h j ∧ f j+τ*h j=w j) ∨ (h j<0 ∧ f j+τ*h j=0)) :
    (∀ s,0≤s → s<τ → ∀ i,0<f i+s*h i ∧ f i+s*h i<w i) ∧
    (∀ s,τ<s → f j+s*h j<0 ∨ w j<f j+s*h j) := by
  constructor
  · intro s s0 st i
    rcases le_total (h i) 0 with down|up
    · constructor
      · rcases down.eq_or_lt with zero|neg
        · simpa [zero] using (start i).1
        · linarith only [(endBox i).1,mul_lt_mul_of_neg_right st neg]
      · linarith only [(start i).2,mul_nonpos_of_nonneg_of_nonpos s0 down]
    · constructor
      · linarith only [(start i).1,mul_nonneg s0 up]
      · rcases up.eq_or_lt with zero|pos
        · simpa [←zero] using (start i).2
        · linarith only [(endBox i).2,mul_lt_mul_of_pos_right st pos]
  · intro s larger;rcases hit with ⟨up,wall⟩|⟨down,wall⟩
    · right;linarith only [wall,mul_lt_mul_of_pos_right larger up]
    · left;linarith only [wall,mul_lt_mul_of_neg_right larger down]

theorem ray_quota {I : Type} [Fintype I] (w f h : V I) (initial : f∈halves w)
    (tangent : ∑ i,h i=0) (t : ℝ) (bounds : ∀ i,0≤f i+t*h i ∧ f i+t*h i≤w i) :
    (fun i=>f i+t*h i)∈halves w := by
  refine ⟨bounds,?_⟩;rw [sum_add_distrib,←mul_sum,tangent,mul_zero,add_zero,initial.2]

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.box_positive
#print axioms SparseHalfSuite.ReplayBounds.box_strict_below
#print axioms SparseHalfSuite.ReplayBounds.endpoint_time
#print axioms SparseHalfSuite.ReplayBounds.first_impact
#print axioms SparseHalfSuite.ReplayBounds.ray_quota

