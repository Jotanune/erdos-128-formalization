import Projection.Deposit.Algebra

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

abbrev Factor := Array ℤ
abbrev Basis := List (ℕ × Mon)
def coef (r : Factor) (a : ℕ) := r[a]?.getD 0
def line (r : Factor) (b : Basis) : Poly :=
  ⟨b.map fun c=>((coef r c.1:ℚ),c.2)⟩
def dot (R : List Factor) (i j : ℕ) := (R.map fun r=>coef r i*coef r j).sum
def strand (R : List Factor) (i : ℕ) (u : Mon) (b : Basis) : Poly :=
  ⟨b.map fun v=>((dot R i v.1:ℚ),u++v.2)⟩
def wedge (R : List Factor) (a b : Basis) : Poly :=
  cat (a.map fun c=>strand R c.1 c.2 b)

variable (x : Assignment)
theorem strand_zero (i : ℕ) (u : Mon) (b : Basis) : value x (strand [] i u b)=0 := by
  induction b with
  | nil=>rfl
  | cons c cs ih=>
    change value x (atom (dot [] i c.1) (u++c.2)+strand [] i u cs)=0
    simp [value_add,value_atom,dot,ih]
theorem strand_more (r : Factor) (R : List Factor) (i : ℕ) (u : Mon) (b : Basis) :
    value x (strand (r::R) i u b)=
       coef r i*mon x u*value x (line r b)+value x (strand R i u b) := by
  induction b with
  | nil=>simp [value,strand,line]
  | cons c cs ih=>
    rcases c with ⟨j,v⟩
    change value x (atom (dot (r::R) i j) (u++v)+strand (r::R) i u cs)=
      _ * value x (atom (coef r j) v+line r cs)+value x (atom (dot R i j) (u++v)+strand R i u cs)
    rw [value_add,value_add,value_add,ih,value_atom,value_atom,value_atom,mon_join]
    have h:dot (r::R) i j=coef r i*coef r j+dot R i j := by simp [dot]
    rw [h];push_cast;ring

theorem wedge_zero (a b : Basis) : value x (wedge [] a b)=0 := by
  induction a with
  | nil=>rfl
  | cons c cs ih=>
    change value x (strand [] c.1 c.2 b+wedge [] cs b)=0
    rw [value_add,strand_zero,ih,zero_add]
theorem wedge_more (r : Factor) (R : List Factor) (a b : Basis) :
    value x (wedge (r::R) a b)=
      value x (line r a)*value x (line r b)+value x (wedge R a b) := by
  induction a with
  | nil=>simp [value,line,wedge,cat]
  | cons c cs ih=>
    change value x (strand (r::R) c.1 c.2 b+wedge (r::R) cs b)=
      value x (atom (coef r c.1) c.2 + line r cs)*_ + value x (strand R c.1 c.2 b+wedge R cs b)
    rw [value_add,value_add,value_add,strand_more,ih,value_atom]
    push_cast;ring

abbrev Form := List (ℕ × ℕ × Poly)
abbrev Frame := ℕ → Basis
def terms (B : Frame) (T : Form) (R : List Factor) :=
  cat (T.map fun z=>z.2.2 * wedge R (B z.1) (B z.2.1))
def bilinear (x : Assignment) (T : Form) (f : ℕ→ℝ) :=
  (T.map fun z=>value x z.2.2*(f z.1*f z.2.1)).sum
def Valid (x : Assignment) (T : Form) := ∀ f,0≤bilinear x T f

theorem terms_zero (B : Frame) (T : Form) : value x (terms B T [])=0 := by
  induction T with
  | nil=>rfl
  | cons z zs ih=>
    change value x (z.2.2*wedge [] (B z.1) (B z.2.1)+terms B zs [])=0
    rw [value_add,value_mul,wedge_zero,mul_zero,ih,zero_add]
theorem terms_more (B : Frame) (T : Form) (r : Factor) (R : List Factor) :
    value x (terms B T (r::R))=
      bilinear x T (fun i=>value x (line r (B i)))+value x (terms B T R) := by
  induction T with
  | nil=>simp [value,terms,cat,bilinear]
  | cons z zs ih=>
    change value x (z.2.2*wedge (r::R) (B z.1) (B z.2.1)+terms B zs (r::R))=
      _ + value x (z.2.2*wedge R (B z.1) (B z.2.1)+terms B zs R)
    rw [value_add,value_add,value_mul,value_mul,wedge_more,ih]
    simp only [bilinear,List.map_cons,List.sum_cons]
    ring
theorem pay (B : Frame) {T : Form} (h : Valid x T) (R : List Factor) :
    0≤value x (terms B T R) := by
  induction R with
  | nil=>rw [terms_zero]
  | cons r rs ih=>
    rw [terms_more]
    exact add_nonneg (h _) ih

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.strand_zero
#print axioms L128.Bound23.Price.Projection.Deposit.strand_more
#print axioms L128.Bound23.Price.Projection.Deposit.wedge_zero
#print axioms L128.Bound23.Price.Projection.Deposit.wedge_more
#print axioms L128.Bound23.Price.Projection.Deposit.terms_zero
#print axioms L128.Bound23.Price.Projection.Deposit.terms_more
#print axioms L128.Bound23.Price.Projection.Deposit.pay
