import Model_Petersen
import Inertia_PieceProfiles

open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck
noncomputable section

def handMask (i : Fin 60) : ℕ := #[31,47,55,79,91,109,115,117,121,143,151,167,179,181,182,241,271,283,331,339,345,346,369,398,403,406,410,434,466,496,527,557,589,613,617,620,625,654,677,678,684,692,740,752,782,841,842,844,856,872,880,902,906,908,914,932,944,968,976,992][i.val]!
def bit (i : Fin 60) (s : Fin 10) : ℕ := if (handMask i).testBit s.val then 1 else 0
def hand (i : Fin 60) (s : Fin 10) : ℝ := bit i s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem hand_table : (∀ i,(∑ s,bit i s)=5 ∧ bill Petersen.adjacent (bit i)=4) ∧
    (∀ s,(∑ i,bit i s)=30) := by decide

theorem hand_five (i : Fin 60) : Five (hand i) := by
  refine ⟨fun s=>?_,?_⟩
  · by_cases h : (handMask i).testBit s.val=true <;> simp [hand,bit,h]
  · change (∑ s,(bit i s:ℝ))=5
    exact_mod_cast ((hand_table.1 i).1)

theorem hand_center (s : Fin 10) : (∑ i,hand i s)=30 := by
  change (∑ i,(bit i s:ℝ))=30
  exact_mod_cast hand_table.2 s

theorem hand_internal (i : Fin 60) :
    (∑ s,∑ t,realMatrix Petersen.adjacent s t*hand i s*hand i t)=4 := by
  have int : (∑ s,∑ t,(if Petersen.adjacent s t then bit i s*bit i t else 0))=4 := (hand_table.1 i).2
  have eq (s t : Fin 10) : realMatrix Petersen.adjacent s t*hand i s*hand i t =
      ((if Petersen.adjacent s t then bit i s*bit i t else 0 : ℕ):ℝ) := by
    cases h : Petersen.adjacent s t <;> simp [realMatrix,hand,h]
  simp_rw [eq]
  exact_mod_cast int

end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.hand_table
#print axioms SparseHalfSuite.PetersenPieces.hand_five
#print axioms SparseHalfSuite.PetersenPieces.hand_center
#print axioms SparseHalfSuite.PetersenPieces.hand_internal
