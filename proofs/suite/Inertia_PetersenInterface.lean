import Inertia_PetersenHands
import Inertia_IndependentGlue
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open Cuts PentagonGluing
noncomputable section

def uniformHand (_ : Fin 60) : ℝ := 1/60

theorem uniform_hand_law : capacities uniformHand := by
  constructor
  · intro j;norm_num [uniformHand]
  · norm_num [uniformHand]

theorem uniform_hand_mean (s : Fin 10) : average uniformHand (fun j=>hand j s)=1/2 := by
  change (∑ j,(1/60:ℝ)*hand j s)=1/2
  rw [←mul_sum,hand_center];norm_num

def interfaceCost (C : M (Fin 10)) (u v : V (Fin 10)) := ∑ s,∑ t,C s t*u s*v t

/-- All 60 optimal hands give the same total charge against a fixed
free hand on a column-regular interface, irrespective of how that hand was selected. -/
theorem uniform_interface (C : M (Fin 10)) (v : V (Fin 10)) (five : Five v) {r : ℝ}
    (cols : ∀ t,(∑ s,C s t)=r) :
    average uniformHand (fun j=>interfaceCost C (hand j) v)=5*r/2 := by
  have move s t : average uniformHand (fun j=>C s t*hand j s*v t)=C s t*v t/2 := by
    have eq : (fun j=>C s t*hand j s*v t)=(fun j=>(C s t*v t)*hand j s) := by funext j;ring
    rw [eq,avg_scale,uniform_hand_mean];ring
  unfold interfaceCost;simp_rw [avg_sum,move]
  rw [sum_comm]
  have term t : (∑ s,C s t*v t/2)=r*v t/2 := by simp only [div_eq_mul_inv,←sum_mul,cols]
  simp_rw [term];rw [show (∑ t,r*v t/2)=r*(∑ t,v t)/2 by simp only [div_eq_mul_inv,←sum_mul,←mul_sum],five.2];ring

/-- The finite receipt for one ten-by-ten interface supplies responses to
each of the sixty possible root hands. The factor 252 is an integer sum. -/
def OptimalResponses (C : M (Fin 10)) : Prop :=
  ∃ choice : Fin 60→Fin 60, (∑ j,interfaceCost C (hand j) (hand (choice j)))≤252

theorem receipt_response {C : M (Fin 10)} (receipt : OptimalResponses C) :
    ∃ choice : Fin 60→Fin 60,average uniformHand (fun j=>interfaceCost C (hand j) (hand (choice j)))≤21/5 := by
  obtain ⟨pick,price⟩ := receipt
  refine ⟨pick,?_⟩
  change (∑ j,(1/60:ℝ)*interfaceCost C (hand j) (hand (pick j)))≤21/5
  rw [←mul_sum];linarith only [price]
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.uniform_hand_law
#print axioms SparseHalfSuite.PetersenPieces.uniform_hand_mean
#print axioms SparseHalfSuite.PetersenPieces.uniform_interface
#print axioms SparseHalfSuite.PetersenPieces.receipt_response
