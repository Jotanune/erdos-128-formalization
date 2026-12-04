import Main_ColoredRootedGramPrice
namespace SparseHalfSuite.ColoredCuts.FlagEncoder

def Shape.positionOf (s:Shape) (u v:Option (Nat×Nat)) (rev:Bool):Option Nat:=do
  let (t,i)←u
  let (q,j)←v
  guard (q=t)
  let n←s.widths[t]?
  let off←s.offsets[t]?
  let a:=if rev then j else i
  let b:=if rev then i else j
  guard (a≤b)
  return off+packed n a b

def Shape.flagOf (s:Shape) (root flag:Nat):Option (Nat×Nat):=do
  let t←key s.roots root
  let r←key s.flags flag
  let n←s.widths[t]?
  guard (r<n)
  return (t,r)

theorem position_of_flags (s:Shape) (root l r:Nat) (rev:Bool):
    s.position root l r rev=s.positionOf (s.flagOf root l) (s.flagOf root r) rev:=by
  cases h:key s.roots root with
  | none=>simp [Shape.position,Shape.positionOf,Shape.flagOf,h]
  | some t=>
    cases u:key s.flags l with
    | none=>simp [Shape.position,Shape.positionOf,Shape.flagOf,h,u]
    | some a=>
      cases v:key s.flags r with
      | none=>simp [Shape.position,Shape.positionOf,Shape.flagOf,h,u,v]
      | some b=>
        cases w:s.widths[t]? with
        | none=>simp [Shape.position,Shape.positionOf,Shape.flagOf,h,u,v,w]
        | some n=>
          cases z:s.offsets[t]? <;> by_cases i:a<n <;> by_cases j:b<n <;>
            simp [Shape.position,Shape.positionOf,Shape.flagOf,h,u,v,w,z,i,j,guard,Alternative.failure]

theorem owner_from_tail (s:Shape) (k m:Nat) (a:ColourData (k+(m+m))) (right:Bool):
    s.ownerOf k m (inducedColours a (leftRight k m right))=
      s.flagOf (cutDown a (Fin.castAdd (m+m))) (cutDown a (leftRight k m right)):=by
  unfold Shape.ownerOf
  rw [shared_root]
  rfl

theorem position_on_draw (s:Shape) (k m:Nat) (a:ColourData (k+(m+m))) (rev:Bool):
    s.bucket k m a rev=s.positionOf
      (s.ownerOf k m (inducedColours a (leftRight k m false)))
      (s.ownerOf k m (inducedColours a (leftRight k m true))) rev:=by
  simp only [owner_from_tail]
  exact position_of_flags s _ _ _ rev
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.position_of_flags
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.owner_from_tail
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.position_on_draw
