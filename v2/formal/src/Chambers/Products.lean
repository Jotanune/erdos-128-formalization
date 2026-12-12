import Chambers.Claims
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 1500000

abbrev Factor := Array ℤ
abbrev Columns := List (ℕ × Mon)
def entry (r : Factor) (a : ℕ) := r[a]?.getD 0
def line (r : Factor) (u : Columns) : Poly :=
  u.map fun c => (entry r c.1,c.2)
def inner (rs : List Factor) (a b : ℕ) : ℤ :=
  (rs.map fun r => entry r a*entry r b).sum
def single (rs : List Factor) (a : ℕ) (u : Mon) (v : Columns) : Poly :=
  v.map fun f => (inner rs a f.1,u.times f.2)
def gram (rs : List Factor) (u v : Columns) : Poly :=
  u.flatMap fun c => single rs c.1 c.2 v

variable {z : State} {s : Shape} {i : ℕ}

theorem single_nil (a : ℕ) (u : Mon) (v : Columns) : val z (single [] a u v) = 0 := by
  induction v with
  | nil => simp [single]
  | cons c cs ih =>
    rw [single,List.map_cons,val_cons]
    simp only [inner,List.map_nil,List.sum_nil,Int.cast_zero,zero_mul,zero_add]
    exact ih

theorem single_cons (r : Factor) (rs : List Factor) (a : ℕ) (u : Mon) (v : Columns) :
    val z (single (r::rs) a u v) = entry r a*u.val z*val z (line r v) + val z (single rs a u v) := by
  induction v with
  | nil => simp [single,line]
  | cons c cs ih =>
    obtain ⟨b,w⟩ := c
    change val z ((inner (r::rs) a b,u.times w)::single (r::rs) a u cs) =
      _ * val z ((entry r b,w)::line r cs) + val z ((inner rs a b,u.times w)::single rs a u cs)
    rw [val_cons,val_cons,val_cons,ih,Mon.times_val]
    rw [show inner (r::rs) a b = entry r a*entry r b + inner rs a b by
      simp only [inner,List.map_cons,List.sum_cons], Int.cast_add,Int.cast_mul]
    ring

theorem gram_nil (u v : Columns) : val z (gram [] u v) = 0 := by
  induction u with
  | nil => simp [gram]
  | cons c cs ih =>
    change val z (single [] c.1 c.2 v ++ gram [] cs v) = 0
    rw [val_append,single_nil,ih,zero_add]

theorem gram_cons (r : Factor) (rs : List Factor) (u v : Columns) :
    val z (gram (r::rs) u v) = val z (line r u)*val z (line r v)+val z (gram rs u v) := by
  induction u with
  | nil => simp [line,gram]
  | cons c cs ih =>
    obtain ⟨a,w⟩ := c
    change val z (single (r::rs) a w v ++ gram (r::rs) cs v) =
      val z ((entry r a,w)::line r cs)*_ + val z (single rs a w v ++ gram rs cs v)
    rw [val_append,val_cons,val_append,single_cons,ih]
    ring

theorem gram_ok (rs : List Factor) (u : Columns) : 0 ≤ val z (gram rs u u) := by
  induction rs with
  | nil => rw [gram_nil]
  | cons r rs ih =>
    rw [gram_cons]
    exact add_nonneg (mul_self_nonneg _) ih

def paired (e c : Bool) (rs : List Factor) (u v : Columns) :=
  mult (budget e) (gram rs u u) ++ mult (bilinear e) (gram rs u v) ++
  mult (lower e c) (gram rs v v)

theorem paired_ok (b : Feasible s z i) (e c : Bool) (hh : isHeavy i e = true)
    (rs : List Factor) (u v : Columns) : 0 ≤ val z (paired e c rs u v) := by
  induction rs with
  | nil => simp only [paired,val_append,val_mult,gram_nil,mul_zero,zero_add,le_refl]
  | cons r rs ih =>
    have H := lower_ok b e c hh (val z (line r u)) (val z (line r v))
    simp only [paired,val_append,val_mult,gram_cons] at ih ⊢
    linarith only [H,ih]

end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.paired_ok
