import Rigidity_PatternBalanced
import Rigidity_ThreeCoverWindow
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]
namespace PatternTriangle
variable {m : ℕ}

def outer (C : PatternTriangle J m) (B : J→Set X) (i : Fin 3) : Set X :=
  {y | (membershipPattern B y).card=m ∧ Disjoint (membershipPattern B y) (C.shape i) ∧ ∀ j,membershipPattern B y≠C.shape j}

theorem measurable_outer (C : PatternTriangle J m) (B : J→Set X) (bm : ∀ j,MeasurableSet (B j)) (i : Fin 3) :
    MeasurableSet (C.outer B i) := measurable_pattern_event B bm (fun P=>P.card=m ∧ Disjoint P (C.shape i) ∧ ∀ j,P≠C.shape j)

omit [MeasurableSpace X] in
theorem outer_incompatible (C : PatternTriangle J m) (B : J→Set X) (size : Fintype.card J=3*m)
    {i j : Fin 3} (ij : i≠j) {x : X} (hx : x∈C.outer B i) : ¬Disjoint (membershipPattern B x) (C.shape j) := by
  intro second
  obtain ⟨k,ki,kj⟩:= (by decide : ∀ a b : Fin 3,∃ k : Fin 3,k≠a ∧ k≠b) i j
  have p := opposite_pattern size (C.size i) (C.size j) hx.1 (C.apart i j ij) hx.2.1.symm second.symm
  have q := opposite_pattern size (C.size i) (C.size j) (C.size k) (C.apart i j ij) (C.apart _ _ ki.symm) (C.apart _ _ kj.symm)
  exact hx.2.2 k (p.trans q.symm)

omit [MeasurableSpace X] in
theorem outer_separate (C : PatternTriangle J m) (B : J→Set X) (size : Fintype.card J=3*m)
    {i j : Fin 3} (ij : i≠j) : Disjoint (C.outer B i) (C.outer B j) :=
  Set.disjoint_left.mpr fun _ l r=>C.outer_incompatible B size ij l r.2.1

omit [MeasurableSpace X] in
theorem outer_away (C : PatternTriangle J m) (B : J→Set X) (i j : Fin 3) :
    Disjoint (C.outer B i) (C.part B j) := Set.disjoint_left.mpr fun _ l r=>l.2.2 j r

theorem outer_cross (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) (size : Fintype.card J=3*m)
    (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) {i j : Fin 3} (ij : i≠j) :
    noEdges μ W (C.outer B i) (C.part B j) := by
  filter_upwards [(finite_pattern_cover μ B stable m cover).2.2] with p cut
  intro hx hy edge
  have dis:=cut edge
  change Disjoint (membershipPattern B p.1) (membershipPattern B p.2) at dis
  rw [show membershipPattern B p.2=C.shape j from hy] at dis
  exact C.outer_incompatible B size ij hx dis
end PatternTriangle
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.PatternTriangle.measurable_outer
#print axioms SparseHalfSuite.Graphon.PatternTriangle.outer_incompatible
#print axioms SparseHalfSuite.Graphon.PatternTriangle.outer_separate
#print axioms SparseHalfSuite.Graphon.PatternTriangle.outer_away
#print axioms SparseHalfSuite.Graphon.PatternTriangle.outer_cross
