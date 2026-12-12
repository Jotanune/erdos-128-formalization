import Universal.Bound

/-! The three domain rows of the S159 receipt. The density endpoints
are exact. Exclusion inside the bands is not presumed. -/
namespace L128.Universal
open Erdos128 Cover
noncomputable section

def bound159 : ℚ := 11617/500000
theorem cover159 : Cover.check (8*bound159) (1/2) (bands bound159) = true := by
  decide +kernel

theorem floor159 : (23/1000:ℝ) ≤ bound159 ∧ (bound159:ℝ) + 7/500000 = bound150 ∧
    8*(bound159:ℝ) = 11617/62500 := by norm_num [bound159,bound150]

theorem domain159 {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w bound159) :
    11617/62500 ≤ density G w ∧ density G w ≤ 1/2 ∧
    ∃ b ∈ bands bound159, Holds b (density G w) := by
  obtain ⟨hl,hh⟩ := domain tf hw ce
  refine ⟨by linarith only [floor159.2.2,hl],hh,?_⟩
  exact Cover.sound cover159 (by push_cast; exact hl) (by push_cast; exact hh)

end
end L128.Universal
#print axioms L128.Universal.domain159
