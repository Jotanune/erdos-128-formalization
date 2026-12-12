import Fork.Moments

/- A common denominator for all entries of a row. This is used both
on single signatures and on types of pairs. -/
namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal
set_option maxHeartbeats 1600000

structure Blend where
  size : ℕ
  col : Row

namespace Blend

def den (x : Blend) := max x.size 1

theorem pos (x : Blend) : 0 < x.den := by unfold den;omega
theorem pos' (x : Blend) : 0 < (x.den:ℝ) := by exact_mod_cast x.pos

theorem den_mk {n : ℕ} (u : Row) (hn : 0<n) : (Blend.mk n u).den=n := max_eq_left hn

def add (n : ℕ) (u v : Blend) : Blend :=
  ⟨u.den*v.den,unite n (scale n v.den u.col) (scale n u.den v.col)⟩
def mul (n : ℕ) (a : ℤ) (b : ℕ) (u : Blend) : Blend :=
  ⟨b*u.den,scale n a u.col⟩
def sub (n : ℕ) (u v : Blend) := add n u (mul n (-1) 1 v)
def fixed (x : ℤ) : Blend := ⟨1,pack 16 (fun _ => x)⟩
def tens (s : Stamp) (u v : Blend) (t : Bool) : Blend :=
  ⟨2*u.den*v.den,pair s u.col v.col t⟩

noncomputable section

def value (n : ℕ) (f : Vec) (u : Blend) := eval n f u.col/(u.den:ℝ)
def entry (u : Blend) (i : ℕ) := (atI u.col i:ℝ)/(u.den:ℝ)

theorem val_add (n : ℕ) (f : Vec) (u v : Blend) :
    value n f (add n u v)=value n f u+value n f v := by
  have hu := u.pos'.ne'
  have hv := v.pos'.ne'
  simp only [value,add,den_mk _ (Nat.mul_pos u.pos v.pos),eval_unite,eval_scale,
    Int.cast_natCast,Nat.cast_mul]
  field_simp
  ring

theorem val_mul (n : ℕ) (f : Vec) (a : ℤ) {b : ℕ} (hb : 0<b) (u : Blend) :
    value n f (mul n a b u)=a/(b:ℝ)*value n f u := by
  have hu := u.pos'.ne'
  have hh : (b:ℝ) ≠ 0 := by positivity
  simp only [value,mul,den_mk _ (Nat.mul_pos hb u.pos),eval_scale,Nat.cast_mul]
  field_simp

theorem val_sub (n : ℕ) (f : Vec) (u v : Blend) :
    value n f (sub n u v)=value n f u-value n f v := by
  rw [sub,val_add,val_mul _ _ _ (by decide : 0<1)]
  norm_num
  ring

theorem at_add {n i : ℕ} (hi : i<n) (u v : Blend) :
    (add n u v).entry i=u.entry i+v.entry i := by
  have hu := u.pos'.ne'
  have hv := v.pos'.ne'
  simp only [entry,add,den_mk _ (Nat.mul_pos u.pos v.pos),unite,scale,
    at_pack _ hi,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp
  ring

theorem at_mul {n i : ℕ} (hi : i<n) (a : ℤ) {b : ℕ} (hb : 0<b) (u : Blend) :
    (mul n a b u).entry i=a/(b:ℝ)*u.entry i := by
  have hu := u.pos'.ne'
  have hh : (b:ℝ) ≠ 0 := by positivity
  simp only [entry,mul,den_mk _ (Nat.mul_pos hb u.pos),scale,
    at_pack _ hi,Int.cast_mul,Nat.cast_mul]
  field_simp

theorem at_sub {n i : ℕ} (hi : i<n) (u v : Blend) :
    (sub n u v).entry i=u.entry i-v.entry i := by
  rw [sub,at_add hi,at_mul hi _ (by decide : 0<1)]
  norm_num
  ring

theorem at_fixed {i : ℕ} (hi : i<16) (a : ℤ) :
    (fixed a).entry i=a := by
  simp only [entry,fixed,den_mk _ (by decide : 0<1),at_pack _ hi,Nat.cast_one,div_one]

end
end Blend
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Blend.val_add
