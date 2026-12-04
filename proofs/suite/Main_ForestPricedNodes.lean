import Main_ForestSharedPolynomials
namespace SparseHalfSuite.ForestArithmetic
variable {n : ℕ} {α : Type}

structure PricedNode (d : TapeModel n α) where
  code : Expr n
  result : Option α
  correct : result=d.run code

namespace PricedNode
variable {d : TapeModel n α}
def const (q : ℚ):PricedNode d:=⟨.const q,d.atom q,rfl⟩
def var (k : Fin n):PricedNode d:=⟨.var k,d.input k,rfl⟩
def unary (op : UnaryOp) (a : PricedNode d):PricedNode d:=
  ⟨.unary op a.code,d.unary op a.result,congrArg (d.unary op) a.correct⟩
def binary (op : BinaryOp) (a b : PricedNode d):PricedNode d:=
  ⟨.binary op a.code b.code,d.binary op a.result b.result,by rw [a.correct,b.correct];rfl⟩
instance : Add (PricedNode d):=⟨binary .add⟩
instance : Neg (PricedNode d):=⟨unary .neg⟩
instance : Sub (PricedNode d):=⟨fun a b=>a+ -b⟩
instance : Mul (PricedNode d):=⟨binary .mul⟩
instance : Div (PricedNode d):=⟨binary .divPositive⟩
instance (i : ℕ) : OfNat (PricedNode d) i:=⟨const i⟩

def four (c : Fin 4→PricedNode d):Option (Fin 4→α):=do
  let a←(c 0).result;let b←(c 1).result;let e←(c 2).result;let f←(c 3).result
  return ![a,b,e,f]
theorem four_eq (c : Fin 4→PricedNode d):four c=d.four (fun k=>(c k).code):=by
  simp only [four,TapeModel.four_eq,PricedNode.correct]
end PricedNode
end SparseHalfSuite.ForestArithmetic
#print axioms SparseHalfSuite.ForestArithmetic.PricedNode.four_eq
