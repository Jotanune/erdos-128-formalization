import Inertia_PetersenInterface
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
noncomputable section

/- The list of optimal five-vertex sets is closed under complementation. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem complementary_hands : ∀ i : Fin 60,∃ j : Fin 60,∀ s : Fin 10,bit i s+bit j s=1 := by
  let rev (k : Fin 60) : Fin 60 := ⟨59-k.val,by omega⟩
  have check : ∀ i s,bit i s+bit (rev i) s=1 := by decide
  exact fun i=>⟨rev i,check i⟩

def panelBits (C : Fin 10→Fin 10→Bool) (s t : Fin 10) : ℕ := if C s t then 1 else 0
def panelMatrix (C : Fin 10→Fin 10→Bool) (s t : Fin 10) : ℝ := panelBits C s t

def handCross (C : Fin 10→Fin 10→Bool) (i j : Fin 60) :=
  ∑ s,∑ t,panelBits C s t*bit i s*bit j t

theorem cast_hand_cross (C : Fin 10→Fin 10→Bool) (i j : Fin 60) :
    (handCross C i j : ℝ)=interfaceCost (panelMatrix C) (hand i) (hand j) := by
  unfold handCross interfaceCost panelMatrix hand
  simp only [Nat.cast_sum,Nat.cast_mul]

/-- Every prescribed root hand has a response costing at most seven selected
incidences: a hand and its complement together cost exactly fifteen. -/
theorem fixed_hand_seven (C : Fin 10→Fin 10→Bool) (reg : ∀ s,(∑ t,panelBits C s t)=3) (i : Fin 60) :
    ∃ j,handCross C i j≤7 := by
  obtain ⟨j,flip⟩ := complementary_hands 0
  have pair s t : panelBits C s t*bit i s*bit 0 t+panelBits C s t*bit i s*bit j t=bit i s*panelBits C s t := by
    rw [←mul_add,flip,mul_one,mul_comm]
  have sum : handCross C i 0+handCross C i j=15 := by
    unfold handCross
    rw [←sum_add_distrib]
    simp_rw [←sum_add_distrib,pair,←mul_sum,reg]
    rw [←sum_mul,(hand_table.1 i).1];norm_num
  by_cases small : handCross C i 0≤7
  · exact ⟨0,small⟩
  · exact ⟨j,by omega⟩
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.complementary_hands
#print axioms SparseHalfSuite.PetersenPieces.cast_hand_cross
#print axioms SparseHalfSuite.PetersenPieces.fixed_hand_seven
