import Main_ForestSharedEnclosures
namespace SparseHalfSuite.ForestArithmetic

/-- The lookup function closes over an already allocated vector. Keeping this
constructor separate prevents eta-expansion from rediscovering all six
partials every time the next arithmetic node looks up one of them. -/
@[noinline] def clippedVector {n : ℕ} (a c : QInterval) (v : Vector QInterval n)
    (box : Fin n→QInterval) (axes : List (Fin n)) : JetData n :=
  (⟨a,c,fun k=>v[k.val]⟩ : JetData n).clip box axes

def vectorClip {n : ℕ} (j : JetData n) (box : Fin n→QInterval) (axes : List (Fin n)) :=
  clippedVector j.valueInterval j.centerInterval (Vector.ofFn j.gradient) box axes

theorem vector_clip_agrees {n : ℕ} (j : JetData n) (b : Fin n→QInterval) (a : List (Fin n)) :
    vectorClip j b a=compactClip j b a := rfl

def vectorJetModel {n : ℕ} (box : Fin n→QInterval) (axes : List (Fin n)):TapeModel n (JetData n):=
  let clip (j : JetData n):=vectorClip j box axes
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

theorem vector_model_agrees {n : ℕ} (b : Fin n→QInterval) (a : List (Fin n)) :
    vectorJetModel b a=jetModel b a := rfl
end SparseHalfSuite.ForestArithmetic
#print axioms SparseHalfSuite.ForestArithmetic.vector_clip_agrees
#print axioms SparseHalfSuite.ForestArithmetic.vector_model_agrees
