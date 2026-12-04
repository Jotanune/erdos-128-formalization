import Rigidity_KernelTests
import Model_Petersen
import Model_Pentagon

open MeasureTheory Set Filter Finset
namespace SparseHalfSuite.Graphon
open FiniteCheck
variable {X : Type} [MeasurableSpace X]

def cycleTest (j i : Fin 5) : ℕ := Pentagon.witness (i+j)

theorem cycle_tests :
    (∀ j i, cycleTest j i ≤ 2) ∧ (∀ j, ∑ i, cycleTest j i = 5) ∧
    (∀ j, bill Pentagon.adjacent (cycleTest j) = 4) ∧
    (∀ i k, Pentagon.adjacent i k = true → ∃ j, 0 < cycleTest j i ∧ 0 < cycleTest j k) := by
  decide

abbrev PetersenEdge := {p : Fin 10 × Fin 10 // Petersen.adjacent p.1 p.2 = true}
/-- Take the star of one ground-set point in the first endpoint and add the second endpoint. -/
def starAt (a b i : Fin 10) : ℕ :=
  if i = b ∨ (Petersen.label i &&& ([1,1,1,1,2,2,2,4,4,8][a.val]!)) ≠ 0 then 2 else 0
def starTest (j : PetersenEdge) := starAt j.val.1 j.val.2

set_option maxRecDepth 8192 in
theorem star_tests :
    (∀ j i, starTest j i ≤ 2) ∧ (∀ j, ∑ i, starTest j i = 10) ∧
    (∀ j, bill Petersen.adjacent (starTest j) = 16) ∧
    (∀ j : PetersenEdge, 0 < starTest j j.val.1 ∧ 0 < starTest j j.val.2) := by
  have checked : ∀ a b : Fin 10, Petersen.adjacent a b = true →
      (∀ i, starAt a b i ≤ 2) ∧ (∑ i, starAt a b i = 10) ∧
      bill Petersen.adjacent (starAt a b) = 16 ∧ 0 < starAt a b a ∧ 0 < starAt a b b := by decide
  have row (j : PetersenEdge) := checked _ _ j.property
  exact ⟨fun j => (row j).1,fun j => (row j).2.1,fun j => (row j).2.2.1,fun j => (row j).2.2.2⟩

theorem restore_pentagon (μ : Measure X) [IsFiniteMeasure μ] (c : X → Fin 5) (hc : Measurable c)
    (masses : partMass μ c = Regular.uniform (Fin 5)) {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Set.Icc 0 1)
    (dom : W ≤ᵐ[μ.prod μ] fun p => realMatrix Pentagon.adjacent (c p.1) (c p.2))
    (extremal : 1/50 ≤ kernelBeta μ W) :
    W =ᵐ[μ.prod μ] fun p => realMatrix Pentagon.adjacent (c p.1) (c p.2) := by
  obtain ⟨cap,quota,bills,cover⟩ := cycle_tests
  apply restore_uniform μ c hc masses _ cycleTest cap quota cover hm hw dom
  intro j
  rw [bills]; norm_num at extremal ⊢; exact extremal

theorem restore_petersen (μ : Measure X) [IsFiniteMeasure μ] (c : X → Fin 10) (hc : Measurable c)
    (masses : partMass μ c = Regular.uniform (Fin 10)) {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Set.Icc 0 1)
    (dom : W ≤ᵐ[μ.prod μ] fun p => realMatrix Petersen.adjacent (c p.1) (c p.2))
    (extremal : 1/50 ≤ kernelBeta μ W) :
    W =ᵐ[μ.prod μ] fun p => realMatrix Petersen.adjacent (c p.1) (c p.2) := by
  obtain ⟨cap,quota,bills,charged⟩ := star_tests
  apply restore_uniform μ c hc masses _ starTest cap quota (fun i j h => ⟨⟨(i,j),h⟩,charged _⟩) hm hw dom
  intro j
  rw [bills]; norm_num at extremal ⊢; exact extremal

end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.cycle_tests
#print axioms SparseHalfSuite.Graphon.star_tests
#print axioms SparseHalfSuite.Graphon.restore_pentagon
#print axioms SparseHalfSuite.Graphon.restore_petersen

