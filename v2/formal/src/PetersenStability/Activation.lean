import PetersenStability.Rates

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


abbrev Bucket := Fin 5 ⊕ Name

def active : Bucket → Colour
  | .inl i => spoke i
  | .inr k => fun j=>decide (P.Adj k j)

def colour (s : Fin 5) (b : Bool) (a : Name) : Bool := decide (spoke s a=b)

def normal (s : Fin 5) (l b : Bool) : Bucket → Bool
  | .inl _ => false
  | .inr k => (!l) || colour s b k

def test (s : Fin 5) (l b : Bool) (J : Bucket) (q : Hand) : Bool :=
  let generic:=decide ((∑a,if inside q a && active J a then
       (if l && colour s b a then 2 else 5) else 0) < 5*level q)
  match J with
  | .inl _ => generic
  | .inr k => if normal s l b J then inside q k else generic

def due (s : Fin 5) (l b : Bool) (J : Bucket) (q : Hand) : ℕ :=
  if test s l b J q then weightNat s l q else 0

def deposit (s : Fin 5) (l b : Bool) (J : Bucket) :=
  ∑q,due s l b J q*level q

def debitN (s : Fin 5) (l b : Bool) (J : Bucket) (a : Name) : ℕ :=
  ∑q,if inside q a then due s l b J q else 0

def bonus (s : Fin 5) (l b : Bool) (J : Bucket) :=
  if normal s l b J then 200 else 0

def penalty (s : Fin 5) (l b : Bool) (J : Bucket) (a : Name) :=
  if active J a then debitN s l b J a -
    ((if colour s b a then lNat l else 0)+bonus s l b J) else 0

def Checked (s : Fin 5) (l b : Bool) (J : Bucket) : Prop :=
  kNat l+(if normal s l b J then 600 else 96)+(∑a,penalty s l b J a) ≤ deposit s l b J

instance (s : Fin 5) (l b : Bool) (J : Bucket) : Decidable (Checked s l b J) := by
  unfold Checked
  infer_instance
attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

theorem price0 : ∀l b J,Checked 0 l b J := by decide +kernel


end
end L128.PetersenStability
#print axioms L128.PetersenStability.price0

