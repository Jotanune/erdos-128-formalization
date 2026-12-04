import Inertia_Contacts
namespace SparseHalfSuite.Contacts.Pentagon

def cycle : Block := ⟨[18,5,10,20,9],[
  [1,1,-1,-1,1],[1,1,1,-1,-1],[-1,1,1,1,-1],[-1,-1,1,1,1],[1,-1,-1,1,1]]⟩

theorem inverse_exact : squareInverse cycle=true := by decide

/-- All independent contacts on the pentagon, before Schur elimination. -/
theorem contacts_exact : (List.range 32).filter (independent cycle) =
    [0,1,2,4,5,8,9,10,16,18,20] := by decide

/-- The diagonal of the pendant Schur complement and both off-diagonal entries
for the two-step and missing-interface extensions, with denominator two. -/
theorem extension_schur : -bil cycle 1 1= -1 ∧ -bil cycle 18 18=0 ∧
    2-bil cycle 18 0=2 ∧ -bil cycle 0 0=0 ∧ -bil cycle 5 5=0 ∧ -bil cycle 18 5= -2 := by decide

end SparseHalfSuite.Contacts.Pentagon
#print axioms SparseHalfSuite.Contacts.Pentagon.inverse_exact
#print axioms SparseHalfSuite.Contacts.Pentagon.contacts_exact
#print axioms SparseHalfSuite.Contacts.Pentagon.extension_schur
