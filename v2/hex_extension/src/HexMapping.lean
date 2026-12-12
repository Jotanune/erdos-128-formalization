import HexTags
import HexAcyclic
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon Vega
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}

omit [Fintype I] in
theorem fee_nonnegative {A : M I} (nn : ∀ i j,0≤A i j) (c : I→Fin 3) (i j : Sites I) :
    0≤matrix A c i j:=by
  rcases i with _|_|_|_ <;> rcases j with _|_|_|_ <;>
    simp only [matrix] <;> first | exact nn _ _ | exact le_rfl | split <;> norm_num

omit [Fintype I] in
theorem inCore_iff (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (k : Fin 3)
    (z : I) (b : Bool) (x : I) :
    route E φ k z b x=none ↔ inCore k (φ x):=core_seat b k (φ x) (contact E z x)

omit [Fintype I] in
theorem core_identified {k : Fin 3} {x : I} (z : I) (b : Bool) (hx : inCore k (φ x)) :
    liftSite E φ k z b x=.inl x:=by
  rw [liftSite,(inCore_iff E φ k z b x).mpr hx]
  rfl

namespace Ground
variable (h : Ground E w t φ)
include h
theorem projection (k : Fin 3) (live : RealEdge E φ k)
    (alone : ∀ l,l≠k → ¬RealEdge E φ l) {z : I} (hz : φ z=core k) (b : Bool) (i j : I) :
    matrixOf E i j ≤ matrix (innerMatrix E φ k) (tint k φ)
      (liftSite E φ k z b i) (liftSite E φ k z b j):=by
  by_cases e : E i j
  · have see {u v} (f : E u v) (c : label k (φ u)=6)
        (d : label k (φ v)=7 ∨ label k (φ v)=8) : contact E z v=true:=by
      have g:=h.fixed _ live _ _ _ ((match_core _ _).mp c) hz ((outside_tags _ _).mp d)
      exact decide_eq_true (g.mp f)
    have frame : allowed (label k (φ i)) (label k (φ j)) (contact E z i) (contact E z j):=by
      refine ⟨?_,see e,see (h.sy e),?_⟩
      · have given:=h.upper k alone i j
        by_contra miss
        norm_num [matrixOf,e,overlay,miss] at given
      · rintro ⟨a,d⟩
        exact h.tf _ _ _ (of_decide_eq_true a) e (h.sy (of_decide_eq_true d))
    have tag : route E φ k z b i=none → route E φ k z b j=none → innerMatrix E φ k i j=1:=by
      intro c d
      have ok : insideAdj E φ k i j:=
        ⟨(inCore_iff _ _ _ _ _ _).mp c,(inCore_iff _ _ _ _ _ _).mp d,e⟩
      simp only [innerMatrix,matrixOf,if_pos ok]
    rw [matrixOf,if_pos e]
    exact (fitted_cost (tint k φ) i j (label k (φ i)) (label k (φ j)) rfl rfl
      (route E φ k z b i) (route E φ k z b j) (fit _ _ _ _ _ frame) tag).ge
  · rw [matrixOf,if_neg e]
    exact fee_nonnegative (fun i j=>(inner_bounds E φ k i j).1) _ _ _

theorem harvest {K:Type} [Fintype K] [DecidableEq K] (f : I→K) (A : M K)
    (dominated : ∀ i j,matrixOf E i j≤A (f i) (f j))
    (v : K) (positive : 0<push f w v) : 1/3≤row A (push f w) v:=by
  obtain ⟨i,hi⟩ : ∃ i,f i=v:=by
    by_contra! hnone
    simp [push,hnone] at positive
  rw [←hi]
  apply (h.low i).trans
  unfold row
  have eq:=push_test f w (A (f i))
  simp only [mul_comm] at eq
  rw [eq]
  apply sum_le_sum
  intro j _
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right (dominated i j) (h.law.1 j)
end Ground

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.fee_nonnegative
#print axioms SparseHalfSuite.Graphon.Third.Six.inCore_iff
#print axioms SparseHalfSuite.Graphon.Third.Six.core_identified
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.projection
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.harvest
