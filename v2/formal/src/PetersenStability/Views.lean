import PetersenStability.StarCut

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


abbrev Hand := Fin 5 × Fin 6 × Bool

def names : List Name := [.inl 0,.inl 1,.inl 2,.inl 3,
  .inr (0,.inl 0),.inr (0,.inr 0),.inr (1,.inl 0),.inr (1,.inr 0),
  .inr (2,.inl 0),.inr (2,.inr 0)]

def extra (s : Fin 5) (i : Fin 6) : Name :=
  ((names.filter (fun a=> !spoke s a)).getD i.val (.inl 0))

def inside (q : Hand) (a : Name) : Bool :=
  if q.2.2 then spoke q.1 a || decide (a=extra q.1 q.2.1)
  else !(spoke q.1 a || decide (a=extra q.1 q.2.1))

def level (q : Hand) : ℕ := if q.2.2 then 2 else 1
def inc (g : Colour) (i : Name) : ℕ := ∑j∈N i,if g j then 1 else 0
def countE (g : Colour) : ℕ := ∑i,if g i then inc g i else 0
def toll (q : Hand) (a : Name) : ℕ := level q-inc (inside q) a
def away (s : Fin 5) (a : Name) := !spoke s a
def sizeOfMask (g : Colour) : ℕ := ∑i, if g i then 1 else 0

attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

theorem menu :
    (∀s a,spoke s a=false ↔ ∃i,a=extra s i) ∧
    (∀s i j,extra s i=extra s j → i=j) ∧
    (∀q,sizeOfMask (inside q)=5 ∧ countE (inside q)=4) ∧
    (∀q a, inside q a=true → inc (inside q) a ≤ level q) ∧
    (∀q a, inside q a=false → level q ≤ inc (inside q) a) ∧
    (∀q b,∃a,inside q a=b ∧ inc (inside q) a=level q) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem field_shape :
    (∀s,countE (spoke s)=0 ∧ countE (away s)=6) ∧
    (∀s a,spoke s a → inc (spoke s) a=0) ∧
    (∀s a,away s a → inc (away s) a=1) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def smallCode (q : Hand) (a : Name) : ℕ := if level q=1 then toll q a else 0

theorem small_shape :
    (∀q,level q=1 → ∑a,smallCode q a=1) ∧
    (∀a,(∑q,smallCode q a)=3) ∧
    (∀q,∀a b,smallCode q a=1 → toll q b=if b=a then 1 else 0) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def countStar (s : Fin 5) (q : Hand) := sizeOfMask (fun a=>inside q a && spoke s a)
def weightNat (s : Fin 5) (l : Bool) (q : Hand) : ℕ :=
  if l then
    if level q=1 then if countStar s q=0 then 200 else if countStar s q=2 then 35 else 20
    else if countStar s q=4 then 90 else 0
  else if level q=1 then 64 else 16

def lNat (l : Bool) : ℕ := if l then 600 else 0
def kNat (l : Bool) : ℕ := if l then 870 else 480
def lambda (l : Bool) : ℝ := if l then 1/4 else 0
def profit (l : Bool) : ℝ := if l then 29/80 else 1/5
def basePrice (s : Fin 5) (l : Bool) (q : Hand) : ℝ := (weightNat s l q:ℝ)/2400


end
end L128.PetersenStability
#print axioms L128.PetersenStability.menu
#print axioms L128.PetersenStability.field_shape
#print axioms L128.PetersenStability.small_shape

