import Main_ForestDirectCorEnclosure
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic

structure Cache where
  jet : Option (JetData 6)
  bound : Option QInterval

def asCache (box : Fin 6→QInterval) (axes : List (Fin 6)) (e : Raw):Cache:=
  ⟨e.forwardJet box axes,enclosure box axes e⟩

def unaryJet (box : Fin 6→QInterval) (axes : List (Fin 6)) :
    UnaryOp → Option (JetData 6)→Option (JetData 6)
  | .neg,a=>do return (←a).neg.clip box axes
  | .abs,_=>none
  | .powNonnegative 0,_=>some ((JetData.constant 1).clip box axes)
  | .powNonnegative (k+1),a=>do
      let x←a
      if 0≤x.valueInterval.lo ∧ 0≤x.centerInterval.lo then
        some ((x.powNonnegative (k+1)).clip box axes) else none

def binaryJet (box : Fin 6→QInterval) (axes : List (Fin 6)) :
    BinaryOp → Option (JetData 6)→Option (JetData 6)→Option (JetData 6)
  | .add,a,b=>do let x←a;let y←b;return (x.add y).clip box axes
  | .mul,a,b=>do let x←a;let y←b;return (x.mul y).clip box axes
  | .divPositive,a,b=>do
      let x←a;let y←b
      if 0<y.valueInterval.lo ∧ 0<y.centerInterval.lo then
        some ((x.divPositive y).clip box axes) else none
  | .minimum,_,_ | .maximum,_,_=>none

def cacheUnary (box : Fin 6→QInterval) (axes : List (Fin 6)) (op : UnaryOp) (a : Cache):Cache:=
  let j:=unaryJet box axes op a.jet
  ⟨j,match j with | some t=>some t.valueInterval | none=>do op.enclose (←a.bound)⟩

def cacheBinary (box : Fin 6→QInterval) (axes : List (Fin 6)) (op : BinaryOp) (a b : Cache):Cache:=
  let j:=binaryJet box axes op a.jet b.jet
  ⟨j,match j with | some t=>some t.valueInterval | none=>do op.enclose (←a.bound) (←b.bound)⟩

theorem unary_fusion (box : Fin 6→QInterval) (axes : List (Fin 6)) (op : UnaryOp) (a : Raw) :
    cacheUnary box axes op (asCache box axes a)=asCache box axes (.unary op a):=by
  cases op with
  | neg | abs=>rfl
  | powNonnegative k=>cases k <;> rfl

theorem binary_fusion (box : Fin 6→QInterval) (axes : List (Fin 6)) (op : BinaryOp) (a b : Raw):
    cacheBinary box axes op (asCache box axes a) (asCache box axes b)=asCache box axes (.binary op a b):=by
  cases op <;> rfl

def cached {n : ℕ} (box : Fin 6→QInterval) (axes : List (Fin 6)) (data : Fin n→Cache):Expr n→Cache
  | .const q=>asCache box axes (.const q)
  | .var k=>data k
  | .unary op a=>cacheUnary box axes op (cached box axes data a)
  | .binary op a b=>cacheBinary box axes op (cached box axes data a) (cached box axes data b)

theorem cached_fusion {n : ℕ} (box : Fin 6→QInterval) (axes : List (Fin 6)) (f : Fin n→Raw)
    (data : Fin n→Cache) (correct : ∀ i,data i=asCache box axes (f i)) (e : Expr n):
    cached box axes data e=asCache box axes (compose f e):=by
  induction e with
  | const _=>rfl
  | var k=>exact correct k
  | unary op a h=>simp only [cached,compose,h,unary_fusion]
  | binary op a b l r=>simp only [cached,compose,l,r,binary_fusion]

/-- Array construction forces the fifteen input jets exactly once. Access by
a bounded index is total, including the otherwise unused denominator slot. -/
def prepared (b : OuterRecord):Vector Cache 15:=
  Vector.ofFn (fun k=>asCache (inputBox b) [0,1,2] (coords b k))

def fast (b : OuterRecord) (data : Vector Cache 15) (e : Tape) :=
  (cached (inputBox b) [0,1,2] (fun k=>data[k]) e).bound

theorem cached_bounds (b : OuterRecord) (e : Tape):
    fast b (prepared b) e=rawEnclosure b e:=by
  unfold fast
  rw [cached_fusion _ _ (coords b) _ (by intro i;simp [prepared])]
  rfl

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.unary_fusion
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.binary_fusion
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.cached_fusion
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.cached_bounds
