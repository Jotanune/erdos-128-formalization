import Inertia_PetersenComplement
import Inertia_PetersenTwoRoots
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts
noncomputable section

def CubicPanel (C : Fin 10→Fin 10→Bool) : Prop :=
  (∀ s,(∑ t,panelBits C s t)=3) ∧ (∀ t,(∑ s,panelBits C s t)=3) ∧
  (∀ i s t,C i s=true → C i t=true → Petersen.adjacent s t=false) ∧
  (∀ j s t,C s j=true → C t j=true → Petersen.adjacent s t=false)

def indicatorBits (v : Fin 10→Bool) (s : Fin 10) : ℕ := if v s then 1 else 0
def freeCross (C : Fin 10→Fin 10→Bool) (i : Fin 60) (v : Fin 10→Bool) :=
  ∑ s,∑ t,panelBits C s t*bit i s*indicatorBits v t
def twiceInternal (v : Fin 10→Bool) := bill Petersen.adjacent (indicatorBits v)

/-- Exact integer assertions on a single ten-by-ten panel, independent of all
piece masses, quotient graphs, and physical-half inequalities. -/
def CubicPanelCensus : Prop := ∀ C,CubicPanel C →
  (∃ pick : Fin 60→Fin 60,(∑ i,handCross C i (pick i))≤252) ∧
  ((∀ i,∃ j,handCross C i j≤4) ∨ ∃ i j,handCross C i j≤3) ∧
  ∃ pick : Fin 60→Fin 10→Bool,(∀ i,(∑ t,indicatorBits (pick i) t)=5) ∧
    (∑ i,freeCross C i (pick i))≤240 ∧
    12*(∑ i,freeCross C i (pick i))+(∑ i,twiceInternal (pick i))≤3120

theorem cubic_transpose {C : Fin 10→Fin 10→Bool} (c : CubicPanel C) : CubicPanel (fun i j=>C j i) :=
  ⟨c.2.1,c.1,c.2.2.2,c.2.2.1⟩

theorem panel_response_of_census (table : CubicPanelCensus) {C : Fin 10→Fin 10→Bool} (c : CubicPanel C) :
    OptimalResponses (panelMatrix C) ∧ OptimalResponses (transposePanel (panelMatrix C)) := by
  have one {D : Fin 10→Fin 10→Bool} (cd : CubicPanel D) : OptimalResponses (panelMatrix D) := by
    obtain ⟨pick,bound⟩ := (table D cd).1
    refine ⟨pick,?_⟩
    simp_rw [←cast_hand_cross]
    exact_mod_cast bound
  exact ⟨one c,one (cubic_transpose c)⟩

theorem empty_panel_responses : OptimalResponses (fun _ _=>0) := by
  refine ⟨fun _=>0,?_⟩;simp [interfaceCost]

theorem free_five (v : Fin 10→Bool) (quota : (∑ t,indicatorBits v t)=5) :
    Five (fun t=>(indicatorBits v t:ℝ)) := by
  refine ⟨fun t=>?_,?_⟩
  · cases h : v t <;> simp [indicatorBits,h]
  · change (∑ t,(indicatorBits v t:ℝ))=5
    exact_mod_cast quota

theorem free_internal (v : Fin 10→Bool) :
    (twiceInternal v:ℝ)=interfaceCost (realMatrix Petersen.adjacent)
      (fun t=>(indicatorBits v t:ℝ)) (fun t=>(indicatorBits v t:ℝ)) := by
  unfold twiceInternal bill interfaceCost
  push_cast
  apply sum_congr rfl;intro s _;apply sum_congr rfl;intro t _
  cases e : Petersen.adjacent s t <;> simp [realMatrix,e]

theorem cast_free_cross (C : Fin 10→Fin 10→Bool) (i : Fin 60) (v : Fin 10→Bool) :
    (freeCross C i v:ℝ)=interfaceCost (panelMatrix C) (hand i) (fun t=>(indicatorBits v t:ℝ)) := by
  unfold freeCross interfaceCost panelMatrix hand
  simp only [Nat.cast_sum,Nat.cast_mul]
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.cubic_transpose
#print axioms SparseHalfSuite.PetersenPieces.panel_response_of_census
#print axioms SparseHalfSuite.PetersenPieces.empty_panel_responses
#print axioms SparseHalfSuite.PetersenPieces.free_five
#print axioms SparseHalfSuite.PetersenPieces.free_internal
#print axioms SparseHalfSuite.PetersenPieces.cast_free_cross
