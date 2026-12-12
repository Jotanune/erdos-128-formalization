import FiniteMirror
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Finite
open Minimum PathStructure DegreeReduction Hexagon Vega Crown
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {n : ℕ}

/-- The forward direction of Łuczak--Polcyn--Reiher, Theorem 1.2,
for nonempty finite graphs, with repetitions in the four list tests.
The two exceptions to surjectivity in the second alternative are
precisely the last vertex of the second interval and the second centre.
No mass, degree or energy estimate occurs in the classification. -/
def StrongBT : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (E : I→I→Prop) [DecidableRel E],
    Symmetric E → Irreflexive E → TriangleFree E → MaximalTF E → FourOccurrenceProperty E →
      (∃ (k : ℕ) (_ : 1≤k) (f : I→Fin (3*k-1)),Function.Surjective f ∧
        ∀ i j,matrixOf E i j=andMatrix k (f i) (f j)) ∨
      (∃ (n : ℕ) (f : I→Site n),(∀ u,u≠farBlue n → u≠Y n → ∃ i,f i=u) ∧
        ∀ i j,matrixOf E i j=graph n (f i) (f j))

theorem calibrated {K:Type} [Fintype K] [DecidableEq K] (f : I→K) (A : M K)
    (adj : ∀ i j,matrixOf E i j=A (f i) (f j)) (low : ∀ i,1/3≤row (matrixOf E) w i)
    (v : K) (positive : 0<push f w v) : 1/3≤row A (push f w) v:=by
  obtain ⟨i,rfl⟩ : ∃ i,f i=v:=by
    by_contra! hnone
    simp [push,hnone] at positive
  have eq : row A (push f w) (f i)=row (matrixOf E) w i := by
    simpa only [row,adj,mul_comm] using push_test f w (A (f i))
  exact eq.symm ▸ low i

theorem and_bound {k : ℕ} (hk : 1≤k) (f : I→Fin (3*k-1))
    (adj : ∀ i j,matrixOf E i j=andMatrix k (f i) (f j)) (law : capacities w) :
    beta (matrixOf E) w ≤ 1/50:=by
  have sy : symm (andMatrix k) := by
    intro i j
    simp only [andMatrix,cyclic,or_comm]
  have bounded : ∀ i j,andMatrix k i j ∈ Set.Icc (0:ℝ) 1:=by
    intro i j
    unfold andMatrix
    split <;> norm_num
  apply (hom_bound f (H:=andMatrix k) (fun i j=>(adj i j).le) law).trans
  exact published_core_transfer _ sy bounded (Arc.ordinary k hk) _ (push_capacity f law)

theorem vega_bound {n : ℕ} (f : I→Site n) (onto : ∀ u,u≠farBlue n → u≠Y n → ∃ i,f i=u)
    (adj : ∀ i j,matrixOf E i j=graph n (f i) (f j)) (law : capacities w)
    (positive : ∀ i,0<w i) (low : ∀ i,1/3≤row (matrixOf E) w i) :
    beta (matrixOf E) w < 1/50:=by
  let g:=mirror ∘ f
  have proj (i j) : matrixOf E i j=graph n (g i) (g j):=
    (adj i j).trans (mirror_graph _ _).symm
  have wf : Weighted (push g w):=by
    refine ⟨push_capacity _ law,?_,calibrated g _ proj low⟩
    intro v h1 h2
    have left : mirror v≠farBlue n :=by
      intro a
      rw [←mirror_root] at a
      exact h1 (by simpa only [mirror_twice] using congrArg mirror a)
    have right : mirror v≠Y n :=by
      intro a
      rw [←mirror_centre] at a
      exact h2 (by simpa only [mirror_twice] using congrArg mirror a)
    obtain ⟨i,t⟩:=onto (mirror v) left right
    apply Six.share_pos g positive (i:=i)
    simp only [g,Function.comp_apply,t,mirror_twice]
  apply (hom_bound g (H:=graph n) (fun i j=>(proj i j).le) law).trans_lt
  exact Third.weighted_vega wf

theorem four_bound (classification : StrongBT) (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (maxi : MaximalTF E) (law : capacities w) (positive : ∀ i,0<w i)
    (low : ∀ i,1/3≤row (matrixOf E) w i) (four : FourOccurrenceProperty E) :
    beta (matrixOf E) w ≤ 1/50:=by
  haveI : Nonempty I:=by
    by_contra h
    letI : IsEmpty I:=not_nonempty_iff.mp h
    have a:=law.2
    simp at a
  rcases classification I E sy ir tf maxi four with ⟨k,hk,f,_,eq⟩|⟨n,f,onto,eq⟩
  · exact and_bound hk f eq law
  · exact (vega_bound f onto eq law positive low).le

end
end SparseHalfSuite.Graphon.Third.Finite
#print axioms SparseHalfSuite.Graphon.Third.Finite.calibrated
#print axioms SparseHalfSuite.Graphon.Third.Finite.and_bound
#print axioms SparseHalfSuite.Graphon.Third.Finite.vega_bound
#print axioms SparseHalfSuite.Graphon.Third.Finite.four_bound
