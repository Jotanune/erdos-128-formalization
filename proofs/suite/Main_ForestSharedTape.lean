import Main_ForestArithmeticJetBernstein
import Std.Data.DHashMap
namespace SparseHalfSuite.ForestArithmetic

deriving instance DecidableEq for Expr
deriving instance Hashable for UnaryOp
deriving instance Hashable for BinaryOp
private instance : Hashable ℚ:=⟨fun q=>mixHash (hash q.num) (hash q.den)⟩
deriving instance Hashable for Expr

/-- All cache entries carry an erased equality to the uncached interpreter
at their actual syntax key. A hash collision never validates an entry. -/
structure TapeModel (n : ℕ) (α : Type) where
  atom : ℚ → Option α
  input : Fin n → Option α
  unary : UnaryOp → Option α → Option α
  binary : BinaryOp → Option α → Option α → Option α

def TapeModel.run {n α} (d : TapeModel n α) : Expr n → Option α
  | .const q=>d.atom q
  | .var k=>d.input k
  | .unary op a=>d.unary op (d.run a)
  | .binary op a b=>d.binary op (d.run a) (d.run b)

abbrev TapeValue {n α} (d : TapeModel n α) (e : Expr n):= {r : Option α // r=d.run e}
abbrev TapeCache {n α} (d : TapeModel n α):=Std.DHashMap (Expr n) (TapeValue d)

private def cachedAt {n α} (d : TapeModel n α) (e : Expr n) (t : TapeCache d)
    (cold : Unit → TapeValue d e × TapeCache d) : TapeValue d e × TapeCache d:=
  match t.get? e with
  | some v => (v,t)
  | none => let (v,t'):=cold (); (v,t'.insert e v)

def TapeModel.shared {n α} (d : TapeModel n α) : (e : Expr n) → TapeCache d → TapeValue d e × TapeCache d
  | .const q,t=>cachedAt d (.const q) t fun _=>(⟨d.atom q,rfl⟩,t)
  | .var k,t=>cachedAt d (.var k) t fun _=>(⟨d.input k,rfl⟩,t)
  | .unary op a,t=>cachedAt d (.unary op a) t fun _=>
    let (u,t'):=d.shared a t
    (⟨d.unary op u.val,congrArg (d.unary op) u.property⟩,t')
  | .binary op a b,t=>cachedAt d (.binary op a b) t fun _=>
    let (u,t'):=d.shared a t
    let (v,t''):=d.shared b t'
    (⟨d.binary op u.val v.val,by rw [u.property,v.property];rfl⟩,t'')

def TapeModel.four {n α} (d : TapeModel n α) (c : Fin 4 → Expr n) : Option (Fin 4 → α):=do
  let (r,t):=d.shared (c 0) {}
  let (s,t):=d.shared (c 1) t
  let (v,t):=d.shared (c 2) t
  let (w,_):=d.shared (c 3) t
  let a←r.val
  let b←s.val
  let e←v.val
  let f←w.val
  return ![a,b,e,f]

theorem TapeModel.four_eq {n α} (d : TapeModel n α) (c : Fin 4 → Expr n):
    d.four c=(do
      let a←d.run (c 0); let b←d.run (c 1); let e←d.run (c 2); let f←d.run (c 3)
      pure ![a,b,e,f]):=by
  have entry (e : Expr n) (t : TapeCache d) : (d.shared e t).1.val=d.run e:=(d.shared e t).1.property
  simp only [TapeModel.four,entry]

end SparseHalfSuite.ForestArithmetic
#print axioms SparseHalfSuite.ForestArithmetic.TapeModel.four_eq
