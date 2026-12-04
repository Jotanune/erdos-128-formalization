import R4_BipartiteGram
open Finset R3Spectral
namespace SparseHalfSuite.BipartiteRank
open R4Bip
noncomputable section
variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq R]

theorem three_coordinates (u : L → ℝ) (w : R → ℝ) (J : L → Finset R)
    (u0 : ∀ i,0≤u i) (w0 : ∀ i,0≤w i) (atoms : ∀ i,w i≤cap)
    (a b : ℝ) (left : ∑ i,u i=a) (right : ∑ i,w i=b) (a0 : 0<a)
    (sm : a≤b) (ab : a+b=1) (degrees : ∀ i,(∑ j∈J i,w j)≤cap) :
    ∃ x y z : L ⊕ R → ℝ,(∀ i,(x i)^2+(y i)^2+(z i)^2=1) ∧
      gram3 x y z∈corr ∧ (∀ i,row (gram3 x y z) (Sum.elim u w) i=0) ∧
      (∑ i,u i*∑ j∈J i,w j*(1+gram3 x y z (.inl i) (.inr j)))≤844561/12500000 := by
  classical
  have witness : Nonempty (Axis w a):=by
    by_cases h : ∀ i,2*w i≤b
    · exact light w a b w0 a0.le (a0.trans_le sm) sm ab right h
    · push_neg at h;obtain ⟨i,hi⟩:=h
      exact heavy w a b i w0 a0 sm ab right (atoms i) hi
  obtain ⟨g⟩:=witness
  let x : L ⊕ R → ℝ:=Sum.elim (fun _=>-1) g.x
  let y : L ⊕ R → ℝ:=Sum.elim (fun _=>0) g.y
  let z : L ⊕ R → ℝ:=Sum.elim (fun _=>0) g.z
  have unit (i) : (x i)^2+(y i)^2+(z i)^2=1:=by
    cases i with
    | inl i=>norm_num [x,y,z]
    | inr j=>exact g.unit j
  refine ⟨x,y,z,unit,gram3corr x y z unit,?_,?_⟩
  · intro i
    apply gram3center
    · simp [x,Fintype.sum_sum_type,g.X,left]
    · simp [y,Fintype.sum_sum_type,g.Y]
    · simp [z,Fintype.sum_sum_type,g.Z]
  · rw [show (844561/12500000:ℝ)=cap^2/2 by norm_num [R4Bip.cap]]
    have eq (i : L) (j : R) : 1+gram3 x y z (.inl i) (.inr j)=1-g.x j := by simp [gram3,x,y,z,sub_eq_add_neg]
    simp_rw [eq]
    apply (mul_le_mul_iff_of_pos_left a0).mp
    rw [Finset.mul_sum]
    calc
      _ = ∑ i,u i*(a*∑ j∈J i,w j*(1-g.x j)) := by
        apply Finset.sum_congr rfl;intro i _;ring
      _ ≤ ∑ i,u i*(cap^2/2) := Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (g.price _ (degrees i)) (u0 i))
      _ = _ := by rw [←Finset.sum_mul,left]
end
end SparseHalfSuite.BipartiteRank
#print axioms SparseHalfSuite.BipartiteRank.three_coordinates
