import LedgerSigns0
import LedgerSigns82
import LedgerSigns164
import LedgerSigns246
import LedgerSigns328
import CoverageGlue
namespace HybridFiniteLift.C243.Parts
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem join164 : ∀ j : Fin 164, wanted (0+j.val) := Catalogue.joinRange (P := wanted) 0 82 82 signs0 signs82
private theorem join246 : ∀ j : Fin 246, wanted (0+j.val) := Catalogue.joinRange (P := wanted) 0 164 82 join164 signs164
private theorem join328 : ∀ j : Fin 328, wanted (0+j.val) := Catalogue.joinRange (P := wanted) 0 246 82 join246 signs246
private theorem join410 : ∀ j : Fin 410, wanted (0+j.val) := Catalogue.joinRange (P := wanted) 0 328 82 join328 signs328
theorem integer_ledger (i : Fin 410) :
    ((pair i).1+(pair i).2)*C243.denominator = C243.num i * denom := by
  have done := join410 i
  simpa only [Nat.zero_add,wanted,Nat.mod_eq_of_lt i.isLt] using done

noncomputable def gram (i : Fin 410) : ℝ := ((pair i).1 : ℝ)/(denom:ℝ)
noncomputable def remaining (i : Fin 410) : ℝ := ((pair i).2 : ℝ)/(denom:ℝ)

theorem two_ledgers (i : Fin 410) : gram i + remaining i = C243.price i := by
  unfold gram remaining C243.price
  rw [← add_div]
  apply (div_eq_div_iff (by exact_mod_cast ne_of_gt positive)
      (by exact_mod_cast ne_of_gt C243.denom_pos)).mpr
  exact_mod_cast integer_ledger i

end HybridFiniteLift.C243.Parts
#print axioms HybridFiniteLift.C243.Parts.integer_ledger
#print axioms HybridFiniteLift.C243.Parts.two_ledgers

