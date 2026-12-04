import Main_ForestSharedTape
import Main_ForestBernsteinCached
namespace SparseHalfSuite.ForestArithmetic

/-- Store the vector of already calculated rational values, including the
partials of a jet. Reading a coordinate then performs no arithmetic. -/
def materialize {n : ℕ} {α : Type} (f : Fin n→α):Fin n→α:=
  let a:=Vector.ofFn f
  fun k=>a[k.val]

@[simp] theorem materialize_eq {n : ℕ} {α : Type} (f : Fin n→α):materialize f=f:=by
  funext k;simp [materialize]

def compactClip {n : ℕ} (j : JetData n) (box : Fin n→QInterval) (axes : List (Fin n)):JetData n:=
  let a : JetData n:=⟨j.valueInterval,j.centerInterval,materialize j.gradient⟩
  a.clip box axes

@[simp] theorem compactClip_eq {n : ℕ} (j : JetData n) (box : Fin n→QInterval) (axes : List (Fin n)):
    compactClip j box axes=j.clip box axes:=by cases j;simp [compactClip]

def intervalModel {n : ℕ} (box : Fin n → QInterval):TapeModel n QInterval:=
  ⟨fun q=>some (.point q),fun i=>some (box i),fun op a=>do op.enclose (←a),
    fun op a b=>do op.enclose (←a) (←b)⟩

theorem interval_model_run {n : ℕ} (box : Fin n→QInterval) (e : Expr n):
    (intervalModel box).run e=e.enclose box:=by
  induction e with
  | const _=>rfl
  | var _=>rfl
  | unary _ _ h=>simp only [TapeModel.run,Expr.enclose,h];rfl
  | binary _ _ _ l r=>simp only [TapeModel.run,Expr.enclose,l,r];rfl

def jetModel {n : ℕ} (box : Fin n→QInterval) (axes : List (Fin n)):TapeModel n (JetData n):=
  let clip (j : JetData n):=compactClip j box axes
  { atom := fun q=>some (clip (.constant q))
    input := fun i=>some (clip (.variableJet box axes i))
    unary := fun op a=>match op with
     | .neg=>do pure (clip (←a).neg)
     | .abs=>none
     | .powNonnegative 0=>some (clip (.constant 1))
     | .powNonnegative (k+1)=>do
        let v←a
        if 0≤v.valueInterval.lo ∧ 0≤v.centerInterval.lo then some (clip (v.powNonnegative (k+1))) else none
    binary := fun op a b=>match op with
     | .add=>do pure (clip ((←a).add (←b)))
     | .mul=>do pure (clip ((←a).mul (←b)))
     | .divPositive=>do
        let v←a;let w←b
        if 0<w.valueInterval.lo ∧ 0<w.centerInterval.lo then some (clip (v.divPositive w)) else none
     | .minimum | .maximum=>none }

theorem jet_model_run {n : ℕ} (box : Fin n→QInterval) (axes : List (Fin n)) (e : Expr n):
    (jetModel box axes).run e=e.forwardJet box axes:=by
  induction e with
  | const _=>simp [TapeModel.run,Expr.forwardJet,jetModel]
  | var _=>simp [TapeModel.run,Expr.forwardJet,jetModel]
  | unary op a ih=>
    cases op with
    | powNonnegative k=>cases k <;> simp only [TapeModel.run,Expr.forwardJet,ih] <;> simp [jetModel]
    | _=>simp only [TapeModel.run,Expr.forwardJet,ih];simp [jetModel]
  | binary op a b ha hb=>cases op <;> simp only [TapeModel.run,Expr.forwardJet,ha,hb] <;> simp [jetModel]

theorem shared_enclosures_eq {n : ℕ} (c : Fin 4→Expr n) (box : Fin n→QInterval):
    (intervalModel box).four c=fourEnclosures c box:=by
  simp only [TapeModel.four_eq,interval_model_run,fourEnclosures]

theorem shared_jets_eq {n : ℕ} (c : Fin 4→Expr n) (box : Fin n→QInterval) (axes : List (Fin n)):
    (jetModel box axes).four c=coefficientForwardJets c box axes:=by
  rw [TapeModel.four_eq];simp only [jet_model_run,coefficientForwardJets]
  cases (c 0).forwardJet box axes <;> cases (c 1).forwardJet box axes <;>
    cases (c 2).forwardJet box axes <;> cases (c 3).forwardJet box axes <;> simp
  funext i;fin_cases i <;> rfl

end SparseHalfSuite.ForestArithmetic
#print axioms SparseHalfSuite.ForestArithmetic.materialize_eq
#print axioms SparseHalfSuite.ForestArithmetic.compactClip_eq
#print axioms SparseHalfSuite.ForestArithmetic.interval_model_run
#print axioms SparseHalfSuite.ForestArithmetic.jet_model_run
#print axioms SparseHalfSuite.ForestArithmetic.shared_enclosures_eq
#print axioms SparseHalfSuite.ForestArithmetic.shared_jets_eq
