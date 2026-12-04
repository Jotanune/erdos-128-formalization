import IntervalReplay
import Main_Core
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def scale : ℝ := unitScale
theorem scale_pos : 0<scale := by norm_num [scale,unitScale]

def Encloses (a : Box) (x : ℝ) : Prop := (a.lo:ℝ)≤x*scale ∧ x*scale≤(a.hi:ℝ)

theorem integer_floor (p q : ℤ) (non : q≠0) : (Box.floorRatio p q:ℝ)≤(p:ℝ)/(q:ℝ) := by
  by_cases neg : q<0
  · have pos : 0<(-q:ℤ) := by omega
    have low : (↑((-p)/(-q):ℤ):ℝ)*(-q:ℝ)≤(-p:ℝ) := by exact_mod_cast Int.ediv_mul_le (-p) pos.ne'
    change ((if q<0 then (-p)/(-q) else p/q:ℤ):ℝ)≤_
    rw [if_pos neg,show (p:ℝ)/(q:ℝ)=(-p:ℝ)/(-q:ℝ) by simp]
    exact (le_div_iff₀ (by exact_mod_cast pos : 0<(-q:ℝ))).mpr low
  · have pos : 0<q := by omega
    simp only [Box.floorRatio,if_neg neg]
    apply (le_div_iff₀ (by exact_mod_cast pos : 0<(q:ℝ))).mpr
    exact_mod_cast Int.ediv_mul_le p non

theorem integer_ceil (p q : ℤ) (non : q≠0) : (p:ℝ)/(q:ℝ)≤(Box.ceilRatio p q:ℝ) := by
  have bound := integer_floor (-p) q non
  change _≤((-Box.floorRatio (-p) q:ℤ):ℝ)
  simp only [Int.cast_neg,neg_div] at bound ⊢
  linarith

theorem raw (z : ℤ) : Encloses (Box.raw z) ((z:ℝ)/scale) := by
  simp [Encloses,Box.raw,div_mul_cancel₀ _ scale_pos.ne']

theorem whole (z : ℤ) : Encloses (Box.whole z) (z:ℝ) := by
  dsimp [Encloses,Box.whole,Box.raw,scale];push_cast;exact ⟨le_rfl,le_rfl⟩

theorem ratio (a b : ℤ) (non : b≠0) : Encloses (Box.ratio a b) ((a:ℝ)/(b:ℝ)) := by
  have lo := integer_floor (a*unitScale) b non
  have hi := integer_ceil (a*unitScale) b non
  have eq : ((a*unitScale:ℤ):ℝ)/(b:ℝ)=(a:ℝ)/(b:ℝ)*scale := by push_cast;dsimp [scale];ring
  rw [eq] at lo hi;exact ⟨lo,hi⟩

theorem sum {a b : Box} {x y : ℝ} (p : Encloses a x) (q : Encloses b y) : Encloses (a.add b) (x+y) := by
  constructor
  · change ((a.lo+b.lo:ℤ):ℝ)≤_;push_cast;rw [add_mul];exact add_le_add p.1 q.1
  · change _≤((a.hi+b.hi:ℤ):ℝ);push_cast;rw [add_mul];exact add_le_add p.2 q.2

theorem negated {a : Box} {x : ℝ} (p : Encloses a x) : Encloses a.neg (-x) := by
  change ((-a.hi:ℤ):ℝ)≤ -x*scale ∧ -x*scale≤((-a.lo:ℤ):ℝ)
  simp only [Int.cast_neg,neg_mul,neg_le_neg_iff];exact ⟨p.2,p.1⟩

theorem difference {a b : Box} {x y : ℝ} (p : Encloses a x) (q : Encloses b y) :
    Encloses (a.sub b) (x-y) := sum p (negated q)
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.scale_pos
#print axioms SparseHalfSuite.ReplayBounds.integer_floor
#print axioms SparseHalfSuite.ReplayBounds.integer_ceil
#print axioms SparseHalfSuite.ReplayBounds.raw
#print axioms SparseHalfSuite.ReplayBounds.whole
#print axioms SparseHalfSuite.ReplayBounds.ratio
#print axioms SparseHalfSuite.ReplayBounds.sum
#print axioms SparseHalfSuite.ReplayBounds.negated
#print axioms SparseHalfSuite.ReplayBounds.difference
