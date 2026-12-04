import RootedCutSquare
import Main_FractionalCut
open Finset R3Spectral HybridFiniteLift SparseHalfSuite SparseHalfSuite.Cuts
namespace HybridQuotaSquare
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem marked_fractional_minimum (A : M ι) (sy : symm A) (diag : ∀ i,A i i=0)
    (w : V ι) (hw : capacities w) (I : ℝ) (floor : ∀ S, I ≤ insideCost A w S)
    (f : (Fin 4 → ι) → V ι) (hf : ∀ r i,0≤f r i ∧ f r i≤w i)
    (flag : (Fin 4 → ι) → (Fin 1 → ι) → ℝ) (mark : (Fin 4 → ι) → Bool) :
    0 ≤ expectation (Fin 4 ⊕ (Fin 1 ⊕ Fin 1)) w
      (rootedProduct (fun r => if mark r then splitBill A w (f r)-I else 0) flag) := by
  apply rooted_gram_nonneg w hw.1 _ _ flag
  intro r
  split
  · obtain ⟨S,h⟩:=round_fractional_cut A sy diag w (f r) (hf r)
    exact sub_nonneg.mpr ((floor S).trans h)
  · exact le_rfl

theorem marked_fractional_purchase (A : M ι) (sy : symm A) (w : V ι) (hw : capacities w)
    (f : (Fin 4 → ι) → V ι) (hf : ∀ r i,0≤f r i ∧ f r i≤w i)
    (g : (Fin 4 → ι) → (Fin 1 → ι) → ℝ) (mark : (Fin 4 → ι) → Bool)
    (ell b cap : ℝ) (ep : 0<ell) (bad : b≤beta A w)
    (density : energy A w≤cap/2) (risk : 0≤cap/2-4*b) :
    0 ≤ expectation (Fin 4 ⊕ (Fin 1 ⊕ Fin 1)) w (rootedProduct (fun r =>
      if mark r then splitBill A w (f r) + ((cap/2-4*b)*ell/2-2*b)
      + ((cap/2-4*b)/(2*ell)-2*b)*((∑ i,f r i)-(∑ i,(w i-f r i)))^2 else 0) g) := by
  apply rooted_gram_nonneg w hw.1 _ _ g
  intro r
  split
  · exact HybridHC.arbitrary A sy w (f r) (fun i=>w i-f r i) hw
      (by funext i; ring) (fun i=>(hf r i).1) (fun i=>sub_nonneg.mpr (hf r i).2)
      ell b cap ep bad density risk
  · exact le_rfl
end
end HybridQuotaSquare
#print axioms HybridQuotaSquare.marked_fractional_minimum
#print axioms HybridQuotaSquare.marked_fractional_purchase
