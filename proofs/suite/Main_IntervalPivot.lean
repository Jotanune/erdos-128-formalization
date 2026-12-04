import Main_IntervalEnergy
open SpectralReplay Finset
namespace SparseHalfSuite.ReplayBounds
noncomputable section

/-- With the nonzero guard, the branch used for counting negative pivots identifies
the sign of every represented real number, even at interval endpoints. -/
theorem pivot_sign {a : Box} {x : ℝ} (p : Encloses a x) (ok : a.avoidZero=true) :
    (a.hi<0 ↔ x<0) ∧ (0<a.lo ↔ 0<x) := by
  have stop : a.hi<0 ∨ 0<a.lo := by simpa [Box.avoidZero] using ok
  have neg (h : a.hi<0) : x<0 := by
    have hh : (a.hi:ℝ)<0 := by exact_mod_cast h
    exact neg_of_mul_neg_left (p.2.trans_lt hh) scale_pos.le
  have pos (h : 0<a.lo) : 0<x := by
    have hh : (0:ℝ)<a.lo := by exact_mod_cast h
    exact pos_of_mul_pos_left (hh.trans_le p.1) scale_pos.le
  rcases stop with hi|lo
  · have x0 := neg hi
    exact ⟨⟨neg,fun _=>hi⟩,⟨pos,fun e=>False.elim ((not_lt_of_ge x0.le) e)⟩⟩
  · have x0 := pos lo
    exact ⟨⟨neg,fun e=>False.elim ((not_lt_of_ge x0.le) e)⟩,⟨pos,fun _=>lo⟩⟩

theorem schur_entry {pivot left top old : Box} {d a b c : ℝ} (pd : Encloses pivot d)
    (pa : Encloses left a) (pb : Encloses top b) (pc : Encloses old c) (ok : pivot.avoidZero=true) :
    Encloses (old.sub ((left.div pivot).mul top)) (c-a/d*b) :=
  difference pc (product (quotient pa pd ok) pb)

def lowerUpdate {I : Type} (A : I→I→ℝ) (j : I) (r s : I) := A r s-A r j/A j j*A j s

/-- Completing the square across an actual scalar pivot.  The tail coordinates
may form any finite index set. -/
theorem scalar_congruence {I : Type} [Fintype I] (r : I→ℝ) (A : I→I→ℝ)
    (v : I→ℝ) (t d : ℝ) (nz : d≠0) :
    d*t^2+2*t*(∑ i,r i*v i)+(∑ i,∑ j,v i*A i j*v j)=
    d*(t+(∑ i,r i*v i)/d)^2+∑ i,∑ j,v i*(A i j-r i/d*r j)*v j := by
  let h := ∑ i,r i*v i
  have eq i j : v i*(A i j-r i/d*r j)*v j = v i*A i j*v j-((r i*v i)/d)*(r j*v j) := by ring
  simp_rw [eq,sum_sub_distrib,←mul_sum]
  have pull : (∑ i, (r i*v i/d)*h)=h/d*h := by simp only [←sum_mul,div_eq_mul_inv];rfl
  change d*t^2+2*t*h+_=d*(t+h/d)^2+(_-∑ i,r i*v i/d*h)
  rw [pull];field_simp;ring

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.pivot_sign
#print axioms SparseHalfSuite.ReplayBounds.schur_entry
#print axioms SparseHalfSuite.ReplayBounds.scalar_congruence

