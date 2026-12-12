import Rigidity_PairedPriceFirst
import Rigidity_PairedPriceSecond
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports.Tet45
open SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

theorem coordinate_tests : (∀ j : Fin 16,j=1 ∨ ∀ k,offerFirst k j≤root k j) ∧
    ∀ j k,offerSecond k j≤root k j := by decide +kernel

theorem mean_hand (h : Fin 4→Fin 16→ℚ) (q : V (Fin 4)) (prob : capacities q)
    (half : ∀ k,(∑ i,h k i)=1/2) (pos : ∀ k i,0≤h k i)
    (cap : ∀ i,mix q (realCorners h) i≤weights q i) : mix q (realCorners h)∈halves (weights q) := by
  constructor
  · intro j;exact ⟨sum_nonneg (fun k _=>mul_nonneg (prob.1 k) (Rat.cast_nonneg.mpr (pos k j))),cap j⟩
  · have halfR (k : Fin 4) : (∑ j,realCorners h k j)=1/2 := by
      have eq:=congrArg (fun z : ℚ=>(z:ℝ)) (half k);push_cast at eq;exact eq
    unfold mix;rw [Finset.sum_comm];simp_rw [←mul_sum,halfR];rw [←sum_mul,prob.2,one_mul]

theorem coordinate_cap (q : V (Fin 4)) (prob : capacities q) (h : Fin 4→Fin 16→ℚ) (j : Fin 16)
    (upper : ∀ k,h k j≤root k j) : mix q (realCorners h) j≤weights q j :=
  sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (upper k)) (prob.1 k))

theorem purchases (q : V (Fin 4)) (prob : capacities q) (order : q 0+q 1≤q 2+q 3) :
    mix q (realCorners offerFirst)∈halves (weights q) ∧ mix q (realCorners offerSecond)∈halves (weights q) := by
  constructor
  · apply mean_hand _ _ prob polar_First.2.1 polar_First.2.2
    intro j;rcases coordinate_tests.1 j with h|h
    · subst j;unfold weights mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
      change ((q 0*(((1/6):ℚ):ℝ))+((q 1*(((1/6):ℚ):ℝ))+((q 2*((0:ℚ):ℝ))+(q 3*((0:ℚ):ℝ)))))≤((q 0*((0:ℚ):ℝ))+((q 1*((0:ℚ):ℝ))+((q 2*(((1/6):ℚ):ℝ))+(q 3*(((1/6):ℚ):ℝ)))))
      push_cast;linarith only [order]
    · exact coordinate_cap q prob _ j h
  · exact mean_hand _ _ prob polar_Second.2.1 polar_Second.2.2 (fun j=>coordinate_cap q prob _ j (coordinate_tests.2 j))

theorem ordered_bound (q : V (Fin 4)) (prob : capacities q) (first : q 1≤q 0) (second : q 3≤q 2)
    (order : q 0+q 1≤q 2+q 3) : beta (massMatrix E) (weights q)≤17/864 := by
  obtain ⟨a,b⟩:=purchases q prob order
  have A:=(beta_le (weights_law prob) a).trans_eq (price_First q)
  have B:=(beta_le (weights_law prob) b).trans_eq (price_Second q)
  have sum:=prob.2;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero] at sum
  change q 0+(q 1+(q 2+q 3))=1 at sum
  have mass : q 0/6+q 1/6+q 2/6+q 3/6=1/6 := by linarith only [sum]
  rw [mass,one_div,←div_eq_mul_inv] at A
  exact (le_min A B).trans (sorted_price _ _ _ _ (div_nonneg (prob.1 0) (by norm_num))
    (div_nonneg (prob.1 1) (by norm_num)) (div_nonneg (prob.1 2) (by norm_num)) (div_nonneg (prob.1 3) (by norm_num)) mass
    (by linarith only [first]) (by linarith only [second]))

end
end SparseHalfSuite.ChvatalModel.Supports.Tet45
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.coordinate_tests
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.mean_hand
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.coordinate_cap
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.purchases
#print axioms SparseHalfSuite.ChvatalModel.Supports.Tet45.ordered_bound
