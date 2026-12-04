import Rigidity_TetraPolar
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Tetra
noncomputable section
variable {I : Type} [Fintype I]

def polarQ (E : I→I→Bool) (x y : I→ℚ) := ∑ i,∑ j,if E i j then x i*y j else 0

def RationalLeaf (E : I→I→Bool) (w h : Fin 4→I→ℚ) : Prop :=
  (∀ k i,0≤h k i ∧ h k i≤w k i) ∧ (∀ k,(∑ i,h k i)=1/2) ∧ ∀ j k,polarQ E (h j) (h k)≤(2*(23/1152):ℚ)
instance (E : I→I→Bool) (w h : Fin 4→I→ℚ) : Decidable (RationalLeaf E w h) := by
  unfold RationalLeaf;infer_instance

theorem cast_polar (E : I→I→Bool) (x y : I→ℚ) :
    (polarQ E x y : ℝ)=form (massMatrix E) (fun i=>(x i:ℝ)) (fun i=>(y i:ℝ)) := by
  unfold polarQ form row;push_cast
  apply sum_congr rfl;intro i _;rw [mul_sum]
  apply sum_congr rfl;intro j _
  cases h:E i j <;> simp [h,massMatrix]

theorem rational_profiles (E : I→I→Bool) (w h : Fin 4→I→ℚ) (cert : RationalLeaf E w h) :
    Covered (massMatrix E) (fun k i=>(w k i:ℝ)) (23/1152) := by
  apply covered_by_profiles _ _ (fun k i=>(h k i:ℝ))
  · intro k;constructor
    · intro i;exact ⟨Rat.cast_nonneg.mpr (cert.1 k i).1,Rat.cast_le.mpr (cert.1 k i).2⟩
    · have eq:=congrArg (fun z : ℚ=>(z:ℝ)) (cert.2.1 k)
      push_cast at eq;exact eq
  · intro j k;rw [←cast_polar]
    have bound : (polarQ E (h j) (h k):ℝ)≤((2*(23/1152):ℚ):ℝ) := Rat.cast_le.mpr (cert.2.2 j k)
    push_cast at bound;exact bound

def halfSplitQ (i j : Fin 4) (w : Fin 4→I→ℚ) (k : Fin 4) (v : I) :=
  if k=i then (w i v+w j v)/2 else w k v

theorem rational_bisection (E : I→I→Bool) (w : Fin 4→I→ℚ) {i j : Fin 4} (ij : i≠j)
    (left : Covered (massMatrix E) (fun k v=>(halfSplitQ i j w k v:ℝ)) (23/1152))
    (right : Covered (massMatrix E) (fun k v=>(halfSplitQ j i w k v:ℝ)) (23/1152)) :
    Covered (massMatrix E) (fun k v=>(w k v:ℝ)) (23/1152) := by
  have eq (a b : Fin 4) : (fun k v=>(halfSplitQ a b w k v:ℝ))=splitVertex a b (fun k v=>(w k v:ℝ)) := by
    funext k v;by_cases h:k=a <;> simp [halfSplitQ,splitVertex,midpoint,h]
  rw [eq] at left right;exact covered_split _ _ _ ij left right
end
end SparseHalfSuite.ChvatalModel.Tetra
#print axioms SparseHalfSuite.ChvatalModel.Tetra.cast_polar
#print axioms SparseHalfSuite.ChvatalModel.Tetra.rational_profiles
#print axioms SparseHalfSuite.ChvatalModel.Tetra.rational_bisection
