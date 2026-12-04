import CheapDiscountModel
open Finset R3Spectral
namespace CheapDiscount
open SparseHalfSuite SparseHalfSuite.Cuts SparseHalfSuite.Minimum SparseHalfSuite.PathStructure SparseHalfSuite.DegreeReduction SparseHalfSuite.Deletion
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Every counterexample with an inexpensive physical cut produces one scalar witness. -/
theorem model_of_counterexample (E:I→I→Prop) [DecidableRel E] (sy:Symmetric E)
    (ir:Irreflexive E) (tf:TriangleFree E) {w:V I} (hw:capacities w)
    (Z:Finset I) (cheap:insideCost (matrixOf E) w Z≤1/25)
    (bad:tPrice≤beta (matrixOf E) w) : Nonempty Model := by
  classical
  let A:=matrixOf E
  obtain ⟨S,_,minS⟩:=univ.exists_min_image (insideCost A w) (show (univ:Finset (Finset I)).Nonempty from ⟨Z,mem_univ _⟩)
  have cmp (W:Finset I):insideCost A w S ≤ insideCost A w W := minS W (mem_univ _)
  have cap:=(cmp Z).trans cheap
  have inside (W:Finset I):insideCost A w Wᶜ=insideCost A w W := by simp only [insideCost,compl_compl,add_comm]
  by_cases side:value w S≤1/2
  · exact oriented_model E sy ir tf hw S side cap cmp bad
  · have total:value w S+value w Sᶜ=1 := (sum_add_sum_compl S w).trans hw.2
    exact oriented_model E sy ir tf hw Sᶜ (by linarith) ((inside S) ▸ cap) (fun W=>(inside S).trans_le (cmp W)) bad

end CheapDiscount
#print axioms CheapDiscount.model_of_counterexample
