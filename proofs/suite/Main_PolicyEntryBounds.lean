import Main_PolicyPhysicalMode
import Main_HitGeometry
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem positive_box {b : Box} (h : 0<b.lo) : b.avoidZero=true := by simp [Box.avoidZero,h]

theorem mobility_bounds {b : Box} {d : ℝ} (h : Encloses b d) (low : 0<b.lo) (hi : b.hi≤unitScale) : 0<d ∧ d≤1 := by
  refine ⟨box_positive b h low,?_⟩
  apply (le_of_mul_le_mul_right _ scale_pos)
  rw [one_mul];have up : (b.hi:ℝ)≤scale := by unfold scale;exact_mod_cast hi
  exact h.2.trans up

theorem max_box {a b : Box} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (⟨max a.lo b.lo,max a.hi b.hi⟩ : Box) (max x y) := by
  unfold Encloses;rw [Int.cast_max,Int.cast_max,max_mul_of_nonneg _ _ scale_pos.le]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

theorem tangent_entry {n : ℕ} (A : M (Fin (n+1))) (d : V (Fin (n+1))) (i j : Fin n)
    (a side col di root : Box) (α : ℤ)
    (a0 : Encloses a (A i.castSucc j.castSucc)) (a1 : Encloses side (A (Fin.last n) j.castSucc))
    (a2 : Encloses col (A i.castSucc (Fin.last n))) (d0 : Encloses di (d i.castSucc)) (d1 : Encloses root (d (Fin.last n)))
    (pi : 0<di.lo) (pr : 0<root.lo) :
    Encloses (((a.sub side).sub col).sub ((Box.raw α).mul ((if i=j then di.inv else z).add root.inv)))
      (pencil (stiffness A) (massPencil d) ((α:ℝ)/scale) i j) := by
  have inv : Encloses (if i=j then di.inv else z) (if i=j then (d i.castSucc)⁻¹ else 0) := by
    by_cases h : i=j
    · simpa only [if_pos h] using reciprocal d0 (positive_box pi)
    · simpa only [if_neg h,z,Int.cast_zero] using whole 0
  exact difference (difference (difference a0 a1) a2) (product (raw α) (sum inv (reciprocal d1 (positive_box pr))))

theorem full_entry {n : ℕ} (A : M (Fin n)) (w D : V (Fin n)) (i j : Fin n)
    (a di deg : Box) (α : ℤ) (a0 : Encloses a (A i j)) (d0 : Encloses di (w i)) (degree : Encloses deg (D i))
    (pi : 0<di.lo) :
    Encloses ((if i=j then a.add (deg.div di) else a).sub
      ((Box.raw α).mul ((if i=j then di.inv else z).add z)))
      (pencil (fullStiffness A w D) (fullMass w) ((α:ℝ)/scale) i j) := by
  have zero : Encloses z 0 := by simpa [z] using whole 0
  have st : Encloses (if i=j then a.add (deg.div di) else a) (fullStiffness A w D i j) := by
    by_cases h : i=j
    · simpa only [fullStiffness,if_pos h] using sum a0 (quotient degree d0 (positive_box pi))
    · simpa only [fullStiffness,if_neg h,add_zero] using a0
  have inv : Encloses (if i=j then di.inv else z) (fullMass w i j) := by
    by_cases h : i=j
    · simpa only [fullMass,if_pos h] using reciprocal d0 (positive_box pi)
    · simpa only [fullMass,if_neg h] using zero
  have padded:=sum inv zero;rw [add_zero] at padded
  exact difference st (product (raw α) padded)
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.positive_box
#print axioms SparseHalfSuite.ReplayBounds.mobility_bounds
#print axioms SparseHalfSuite.ReplayBounds.max_box
#print axioms SparseHalfSuite.ReplayBounds.tangent_entry
#print axioms SparseHalfSuite.ReplayBounds.full_entry

