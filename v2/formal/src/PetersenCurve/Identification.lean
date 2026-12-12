import PetersenCurve.Endpoint

/- Identify the ten parity labels with all two-element subsets
   of a five-element set, in increasing order. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def label : Name → Fin 5 × Fin 5
  | .inl x => (0,x.succ)
  | .inr (k,.inl _) => if k.val=0 then (3,4) else if k.val=1 then (2,4) else (2,3)
  | .inr (k,.inr _) => (1,k.succ.succ)

def separate (x y : Fin 5 × Fin 5) : Prop :=
  x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2

instance (x y : Fin 5 × Fin 5) : Decidable (separate x y) := by
  unfold separate
  infer_instance

instance : DecidableRel petersen.Adj := by
  rintro (x|⟨j,(u|u)⟩) (y|⟨k,(v|v)⟩) <;>
    simp only [petersen,Examples.graph,Examples.edges,Examples.paired,
      Examples.joined,Examples.shift,Examples.sees,Examples.bit] <;> infer_instance

attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

theorem identification :
    (∀ x,(label x).1<(label x).2) ∧
    (∀ i j : Fin 5,i<j → ∃ x,label x=(i,j)) ∧
    (∀ x y,label x=label y → x=y) ∧
    (∀ x y,petersen.Adj x y ↔ separate (label x) (label y)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

/-- Balanced ten-class quotient, in the disjoint-pair convention. -/
theorem finite_petersen {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (tf : TriangleFree G) (hw : Normalized w) :
    (cut G w ≤ 3/100 ∧ 1/50 ≤ beta G w) ↔
      ∃ π : V → Name, (∀ a, (∑ i,if π i=a then w i else 0)=1/10) ∧
        ∀ i j,0<w i → 0<w j → (G.Adj i j ↔ separate (label (π i)) (label (π j))) := by
  rw [finite_endpoint tf hw]
  unfold IsPetersen
  simp only [identification.2.2.2]
  rfl

end L128.PetersenCurve
#check L128.PetersenCurve.finite_petersen
#print axioms L128.PetersenCurve.identification
#print axioms L128.PetersenCurve.finite_petersen

