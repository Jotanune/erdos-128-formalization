import Mathlib.Data.Int.Basic
namespace SparseHalfSuite.PieceCover

def scale : ℤ := 360448
structure Box where
  al : ℤ
  au : ℤ
  ul : ℤ
  uu : ℤ
  vl : ℤ
  vu : ℤ
  deriving DecidableEq, Repr

def moment (t : ℤ) := if 2*t≤scale then t*scale else t^2+(scale-t)^2
def invoice (b : Box) : ℤ := 20*(b.au^2*moment b.uu+(scale-b.al)^2*moment b.vu)+
    b.al*(scale-b.al)*(75*scale-33*max b.ul b.vl)*scale

def outside (b : Box) : Prop := 7*(scale-b.al)*scale<8*b.al*b.ul ∨ 7*b.au*scale<8*(scale-b.au)*b.vl
instance (b : Box) : Decidable (outside b) := inferInstanceAs (Decidable (_ ∨ _))

def legal (b : Box) : Prop := 0≤b.al ∧ scale≤2*b.al ∧ b.au≤scale ∧
  0≤b.ul ∧ b.uu≤scale ∧ 0≤b.vl ∧ b.vu≤scale
instance (b : Box) : Decidable (legal b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- A proof tree. Each cut may use any integer threshold, so the real
closed-box coverage is independent of the splitting heuristic. -/
inductive Receipt : Box→ℕ→ℕ→Prop where
  | paid {b} : legal b → invoice b≤20*scale^4 → Receipt b 1 0
  | empty {b} : legal b → outside b → Receipt b 0 1
  | splitA {b m p q r s} : Receipt {b with au:=m} p q → Receipt {b with al:=m} r s → Receipt b (p+r) (q+s)
  | splitU {b m p q r s} : Receipt {b with uu:=m} p q → Receipt {b with ul:=m} r s → Receipt b (p+r) (q+s)
  | splitV {b m p q r s} : Receipt {b with vu:=m} p q → Receipt {b with vl:=m} r s → Receipt b (p+r) (q+s)

def root : Box := ⟨scale/2,7*scale/11,0,scale,0,scale⟩

theorem root_legal : legal root := by decide
end SparseHalfSuite.PieceCover
#print axioms SparseHalfSuite.PieceCover.root_legal
