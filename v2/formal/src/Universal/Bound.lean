import Universal.Density

/-! The three domain rows of the S150 receipt. The density endpoints
are exact. Exclusion inside the bands is not presumed. -/
namespace L128.Universal
open Erdos128 Cover
noncomputable section

def bound150 : ℚ := 1453/62500
theorem cover150 : Cover.check (8*bound150) (1/2) (bands bound150) = true := by
  decide +kernel

theorem floor150 : (23/1000:ℝ) ≤ bound150 ∧ (bound150:ℝ) < 93/4000 ∧
    8*(bound150:ℝ) = 2906/15625 := by norm_num [bound150]

theorem domain150 {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w bound150) :
    2906/15625 ≤ density G w ∧ density G w ≤ 1/2 ∧
    ∃ b ∈ bands bound150, Holds b (density G w) := by
  obtain ⟨hl,hh⟩ := domain tf hw ce
  refine ⟨by linarith only [floor150.2.2,hl],hh,?_⟩
  exact Cover.sound cover150 (by push_cast; exact hl) (by push_cast; exact hh)

end
end L128.Universal
#print axioms L128.Universal.domain150
