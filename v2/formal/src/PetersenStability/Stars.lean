import PetersenStability.Coupling

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


abbrev Colour := Name → Bool
def spoke (s : Fin 5) (a : Name) : Bool := decide ((label a).1=s ∨ (label a).2=s)
def painted (s : Fin 5) (b : Bool) (a : Name) : Bool :=
  if spoke s a then b else !b
def countMono (f : Colour) : ℕ := ∑i,∑j∈N i,if f i=f j then 1 else 0
def Star (f : Colour) : Prop := ∃s b,∀a,f a=painted s b a
def Pairable (f : Colour) : Prop := ∀a, f a=true → ∀b,P.Adj a b → f b=false
def Classified (f : Colour) : Prop :=
  (∃s,∀a,f a=true → spoke s a=true) ∨ ∃k,∀a,f a=true → P.Adj k a

attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

instance (f : Colour) : Decidable (Star f) := by unfold Star;infer_instance
instance (f : Colour) : Decidable (Pairable f) := by unfold Pairable;infer_instance
instance (f : Colour) : Decidable (Classified f) := by unfold Classified;infer_instance

theorem stars :
    (∀s b,countMono (painted s b)=6) ∧
    (∀s b t d i,(∀a,a≠i→painted s b a=painted t d a) → painted s b i=painted t d i) ∧
    (∀s b i,(∑j∈N i, if painted s b i=painted s b j then (1:ℕ) else 0)≤1) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem minimum_star : ∀f:Colour, countMono f<8→Star f := by
  decide +kernel

theorem independent_types : ∀f:Colour, Pairable f→Classified f := by
  decide +kernel


end
end L128.PetersenStability
#print axioms L128.PetersenStability.stars
#print axioms L128.PetersenStability.minimum_star
#print axioms L128.PetersenStability.independent_types

