import Main_ForestArchiveRegistry
namespace SparseHalfSuite.Cuts.Archive

structure Digits where
  out : Array (Option ℕ)
  number : ℕ
  used : Bool
  valid : Bool

def Digits.finish (a : Digits) := a.out.push (if a.used then some a.number else none)

def Digits.step (a : Digits) (c : Char) : Digits :=
  if c='/' then ⟨a.finish,0,false,a.valid⟩
  else if c.isDigit then ⟨a.out,10*a.number+(c.toNat-'0'.toNat),true,a.valid⟩
  else ⟨a.out,a.number,a.used,false⟩

def decimalSlots (s : String) : Array (Option ℕ) :=
  let a:=s.toList.foldl Digits.step ⟨#[],0,false,true⟩
  if a.valid then a.finish else #[]

theorem digits_delimiter (a : Digits) : (Digits.step a '/').out=a.finish := by simp [Digits.step]
theorem digits_empty : decimalSlots "/"=#[none,none] := by decide
end SparseHalfSuite.Cuts.Archive
#print axioms SparseHalfSuite.Cuts.Archive.digits_delimiter
#print axioms SparseHalfSuite.Cuts.Archive.digits_empty
