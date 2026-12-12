import Projection.Binder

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

abbrev Mon := List ℕ
abbrev Assignment := ℕ → ℝ
abbrev Summand := ℚ × Mon
structure Poly where
  rows : List Summand

def mon (x : Assignment) (m : Mon) := (m.map x).prod
def amount (x : Assignment) (z : Summand) := (z.1:ℝ)*mon x z.2
def value (x : Assignment) (p : Poly) := (p.rows.map (amount x)).sum
def atom (q : ℚ) (m : Mon) : Poly := ⟨[(q,m)]⟩
def C (q : ℚ) := atom q []
def X (i : ℕ) := atom 1 [i]
def scale (q : ℚ) (p : Poly) : Poly := ⟨p.rows.map fun z=>(q*z.1,z.2)⟩
def cat (t : List Poly) : Poly := ⟨t.flatMap Poly.rows⟩
def byTerm (z : Summand) (p : Poly) : Poly :=
  ⟨p.rows.map fun a=>(z.1*a.1,z.2++a.2)⟩
def add (p q : Poly) : Poly := ⟨p.rows++q.rows⟩
def multiply (p q : Poly) := cat (p.rows.map fun z=>byTerm z q)
instance : Add Poly := ⟨add⟩
instance : Mul Poly := ⟨multiply⟩
instance : Sub Poly := ⟨fun p q=>p+scale (-1) q⟩
instance : OfNat Poly 0 := ⟨⟨[]⟩⟩
instance : OfNat Poly 1 := ⟨C 1⟩
def squared (p : Poly) := p*p

theorem mon_join (x : Assignment) (m n : Mon) :
    mon x (m++n)=mon x m*mon x n := by simp [mon]
theorem value_atom (x : Assignment) (q : ℚ) (m : Mon) :
    value x (atom q m)=q*mon x m := by simp [value,atom,amount]
theorem value_C (x : Assignment) (q : ℚ) :
    value x (C q)=q := by simp [C,value_atom,mon]
theorem value_X (x : Assignment) (i : ℕ) :
    value x (X i)=x i := by simp [X,value_atom,mon]
theorem value_zero (x : Assignment) : value x 0=0 := rfl
theorem value_one (x : Assignment) : value x 1=1 := by
  change value x (C 1)=_
  simp [value_C]
theorem value_add (x : Assignment) (p q : Poly) :
    value x (p+q)=value x p+value x q := by
  change value x (add p q)=_
  simp [value,add]
theorem value_scale (x : Assignment) (q : ℚ) (p : Poly) :
    value x (scale q p)=q*value x p := by
  rcases p with ⟨xs⟩
  induction xs with
  | nil=>simp [scale,value]
  | cons a xs ih=>
    simp only [scale,value,List.map_cons,List.sum_cons,amount,Rat.cast_mul] at ih ⊢
    rw [ih];ring
theorem value_sub (x : Assignment) (p q : Poly) :
    value x (p-q)=value x p-value x q := by
  change value x (p+scale (-1) q)=_
  rw [value_add,value_scale];push_cast;ring
theorem value_cat (x : Assignment) (t : List Poly) :
    value x (cat t)=(t.map (value x)).sum := by
  induction t with
  | nil=>rfl
  | cons a xs ih=>
    rw [show cat (a::xs)=a+cat xs by rfl,value_add,ih]
    simp
theorem value_byTerm (x : Assignment) (z : Summand) (p : Poly) :
    value x (byTerm z p)=amount x z*value x p := by
  rcases p with ⟨xs⟩
  induction xs with
  | nil=>simp [value,byTerm]
  | cons a xs ih=>
    simp only [byTerm,value,List.map_cons,List.sum_cons,amount,Rat.cast_mul,mon_join] at ih ⊢
    rw [ih];ring
theorem value_mul (x : Assignment) (p q : Poly) :
    value x (p*q)=value x p*value x q := by
  change value x (multiply p q)=_
  simp only [multiply,value_cat,List.map_map,Function.comp_def,value_byTerm]
  rcases p with ⟨xs⟩
  induction xs with
  | nil=>simp [value]
  | cons a xs ih=>
    simp only [List.map_cons,List.sum_cons,value] at ih ⊢
    rw [ih];ring
theorem value_squared (x : Assignment) (p : Poly) :
    value x (squared p)=(value x p)^2 := by rw [squared,value_mul,sq]

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.mon_join
#print axioms L128.Bound23.Price.Projection.Deposit.value_atom
#print axioms L128.Bound23.Price.Projection.Deposit.value_C
#print axioms L128.Bound23.Price.Projection.Deposit.value_X
#print axioms L128.Bound23.Price.Projection.Deposit.value_zero
#print axioms L128.Bound23.Price.Projection.Deposit.value_one
#print axioms L128.Bound23.Price.Projection.Deposit.value_add
#print axioms L128.Bound23.Price.Projection.Deposit.value_scale
#print axioms L128.Bound23.Price.Projection.Deposit.value_sub
#print axioms L128.Bound23.Price.Projection.Deposit.value_cat
#print axioms L128.Bound23.Price.Projection.Deposit.value_byTerm
#print axioms L128.Bound23.Price.Projection.Deposit.value_mul
#print axioms L128.Bound23.Price.Projection.Deposit.value_squared
