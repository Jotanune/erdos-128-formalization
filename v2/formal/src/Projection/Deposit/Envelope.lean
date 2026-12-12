import Projection.Deposit.Check

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

structure Range (x : Assignment) (sc : Bool) : Prop where
  pos : ∀ i:ℕ, i≠20→0≤x i
  upper : |x 20|≤1
  theta : sc=true→0≤x 20

def cancelTheta (m : Mon) := m.filter (·≠20)
structure Witness where
  key : Mon
  left : ℚ
  right : ℚ

def Witness.pick (a : Witness) (i : Bool) := atom (if i then a.left else a.right) a.key
def Witness.bill (a : Witness) (sc : Bool) : Poly :=
  if sc then atom (max a.left a.right) a.key
  else atom ((a.left+a.right)/2) a.key + atom (|a.left-a.right|/2) (cancelTheta a.key)
def branch (l : List Witness) (i : Bool) := cat (l.map fun w=>w.pick i)
def envelope (l : List Witness) (sc : Bool) := cat (l.map fun w=>w.bill sc)

variable {x : Assignment} {sc : Bool}
theorem Range.mon_pos (h : Range x true) (m : Mon) : 0≤mon x m := by
  induction m with
  | nil=>simp [mon]
  | cons i l ih=>
    change 0≤x i*mon x l
    apply mul_nonneg _ ih
    by_cases hi:i=20
    · exact hi.symm ▸ h.theta rfl
    · exact h.pos i hi

theorem Range.mon_bound (h : Range x sc) (m : Mon) : |mon x m|≤mon x (cancelTheta m) := by
  induction m with
  | nil=>simp [cancelTheta,mon]
  | cons i l ih=>
    change |x i*mon x l|≤_
    rw [abs_mul]
    by_cases hi:i=20
    · subst i
      rw [show cancelTheta (20::l)=cancelTheta l by simp [cancelTheta]]
      exact (mul_le_of_le_one_left (abs_nonneg _) h.upper).trans ih
    · rw [show cancelTheta (i::l)=i::cancelTheta l by simp [cancelTheta,hi]]
      rw [abs_of_nonneg (h.pos _ hi)]
      exact mul_le_mul_of_nonneg_left ih (h.pos _ hi)

theorem Witness.upper (h : Range x sc) (a : Witness) (i : Bool) :
    value x (a.pick i)≤value x (a.bill sc) := by
  cases sc
  · have hb := mul_le_mul_of_nonneg_left (h.mon_bound a.key) (abs_nonneg ((a.left:ℝ)-a.right))
    rw [←abs_mul] at hb
    have hu:=abs_le.mp hb
    cases i <;> simp only [pick,bill,Bool.false_eq_true,↓reduceIte,value_atom,value_add] <;>
      push_cast <;> linarith only [hu.1,hu.2]
  · simp only [pick,bill,↓reduceIte,value_atom]
    apply mul_le_mul_of_nonneg_right _ (h.mon_pos _)
    cases i <;> simp

theorem envelope_ok (h : Range x sc) (l : List Witness) (i : Bool) :
    value x (branch l i)≤value x (envelope l sc) := by
  induction l with
  | nil=>exact le_rfl
  | cons a xs ih=>
    change value x (a.pick i+branch xs i)≤value x (a.bill sc+envelope xs sc)
    rw [value_add,value_add]
    exact add_le_add (a.upper h i) ih

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Range.mon_pos
#print axioms L128.Bound23.Price.Projection.Deposit.Range.mon_bound
#print axioms L128.Bound23.Price.Projection.Deposit.Witness.upper
#print axioms L128.Bound23.Price.Projection.Deposit.envelope_ok
