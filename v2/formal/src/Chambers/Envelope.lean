import Chambers.Algebra

/-! Termwise upper envelopes. The powers of a hidden variable need only
lie in [0,1]. Odd powers of the signed variables use one absolute factor. -/
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 1500000

def Mon.plain (u : Mon) := {u with x := 0}
def Mon.cap (u : Mon) := {u with h := 2*(u.h/2),q := 2*(u.q/2),x := 0}
def Mon.clear (u : Mon) : Bool := u.h%2 == 0 && u.q%2 == 0
def Mon.factor (u : Mon) : ℤ := if u.h%2 = 0 then 2 else 1

variable {z : State} {u : Mon}

theorem even_nonneg (x : ℝ) (n : ℕ) : 0 ≤ x^(2*n) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem Mon.cap_nn (b : Bounds z) (u : Mon) : 0 ≤ u.cap.val z := by
  have ha := b.a
  have hm := b.m
  have ht := b.t
  have hp := b.p
  have hj := b.j
  have hk := b.k
  have hh := even_nonneg z.h (u.h/2)
  have hq := even_nonneg z.q (u.q/2)
  simp only [Mon.val,Mon.cap,pow_zero]
  positivity

theorem Mon.clear_nn (b : Bounds z) (c : u.clear = true) : 0 ≤ u.plain.val z := by
  simp only [clear,Bool.and_eq_true,beq_iff_eq] at c
  rw [show u.plain = u.cap by
    simp only [plain,cap,show 2*(u.h/2)=u.h by omega,show 2*(u.q/2)=u.q by omega]]
  exact cap_nn b u

theorem Mon.plain_val (z : State) (u : Mon) :
    u.val z = u.plain.val z * z.x^u.x := by simp [Mon.val,plain]

theorem Mon.odd_factor (z : State) (u : Mon) :
    u.plain.val z = u.cap.val z * (z.h^(u.h%2)*z.q^(u.q%2)) := by
  have hh : z.h ^ u.h = z.h^(2*(u.h/2))*z.h^(u.h%2) := by rw [← pow_add];congr 1;omega
  have hq : z.q ^ u.q = z.q^(2*(u.q/2))*z.q^(u.q%2) := by rw [← pow_add];congr 1;omega
  simp only [plain,cap,Mon.val,hh,hq]
  ring

theorem Mon.two_abs (b : Bounds z) (u : Mon) : 2*|u.plain.val z| ≤ (u.factor:ℝ)*u.cap.val z := by
  have hh : 2*|z.h^(u.h%2)| ≤ (u.factor:ℝ) := by
    unfold factor
    rcases (show u.h%2=0 ∨ u.h%2=1 by omega) with e|e
    · norm_num [e]
    · have h : |z.h| ≤ 1/2 := abs_le.mpr ⟨b.hl,b.hu⟩
      norm_num [e]
      linarith only [h]
  have hq : |z.q^(u.q%2)| ≤ 1 := by
    rcases (show u.q%2=0 ∨ u.q%2=1 by omega) with e|e
    · norm_num [e]
    · rw [e,pow_one]
      exact abs_le.mpr ⟨b.ql,b.qr⟩
  have h := mul_le_mul_of_nonneg_right
    (le_trans (mul_le_of_le_one_right (mul_nonneg zero_le_two (abs_nonneg _)) hq) hh)
    (u.cap_nn b)
  rw [odd_factor,abs_mul,abs_of_nonneg (u.cap_nn b),abs_mul]
  linarith only [h]

theorem middle_signed {l h a w v : ℝ} (hl : l ≤ a) (hh : a ≤ h) (hv : 2*|v| ≤ w) :
    4*(a*v) ≤ 2*(l+h)*v + (h-l)*w := by
  have h₀ := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (hl.trans hh))
  rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hv] at h₀
    linarith only [h₀,mul_le_mul_of_nonneg_right hh hv]
  · rw [abs_of_nonpos hv] at h₀
    linarith only [h₀,mul_le_mul_of_nonpos_right hl hv]

theorem hidden_signed {a w v t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hv : 2*|v| ≤ w) :
    4*(a*(v*t)) ≤ 2*|a| *w := by
  have H := le_abs_self (a*(v*t))
  rw [abs_mul,abs_mul,abs_of_nonneg ht] at H
  have E := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (abs_nonneg v) hu) (abs_nonneg a)
  linarith only [H,E,mul_le_mul_of_nonneg_left hv (abs_nonneg a)]

structure Witness where
  word : Mon
  l : ℤ
  b : ℤ
  r : ℤ
  deriving Inhabited

def Witness.fee (v : Witness) (i : ℕ) : ℤ :=
  if i = 1 then v.b else if v.word.x = 0 then (if i = 0 then v.l else v.r) else 0
def Witness.low (v : Witness) := min v.l (min v.b v.r)
def Witness.high (v : Witness) := max v.l (max v.b v.r)
def Witness.major (v : Witness) : Poly :=
  let u := v.word
  if u.x = 0 then
    if u.clear then [(4*v.high,u.plain)] else
      [(2*(v.low+v.high),u.plain),((v.high-v.low)*u.factor,u.cap)]
  else if u.clear then [(4*max 0 v.b,u.plain)] else [(2*|v.b| *u.factor,u.cap)]

theorem Witness.upper (b : Bounds z) (v : Witness) (i : ℕ) :
    4*((v.fee i:ℝ)*v.word.val z) ≤ val z v.major := by
  rw [Mon.plain_val]
  by_cases hx : v.word.x=0
  · have hlo : (v.low:ℝ) ≤ v.fee i := by
      exact_mod_cast (show v.low ≤ v.fee i by unfold low fee;split_ifs <;> omega)
    have hhi : (v.fee i:ℝ) ≤ v.high := by
      exact_mod_cast (show v.fee i ≤ v.high by unfold high fee;split_ifs <;> omega)
    by_cases hc : v.word.clear = true
    · simp only [major,hx,hc,if_true,pow_zero,mul_one,val_cons,val_nil,add_zero,
        Int.cast_mul,Int.cast_ofNat]
      linarith only [mul_le_mul_of_nonneg_right hhi (Mon.clear_nn b hc)]
    · simp only [major,hx,hc,Bool.false_eq_true,if_true,if_false,pow_zero,mul_one,val_cons,val_nil,add_zero,
        Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_sub]
      linarith only [middle_signed hlo hhi (v.word.two_abs b)]
  · have ht := pow_nonneg b.x v.word.x
    have hu := pow_le_one₀ b.x b.xc (n:=v.word.x)
    by_cases hc : v.word.clear = true
    · have hv := Mon.clear_nn b hc
      have hh : (v.fee i:ℝ) ≤ (max 0 v.b:ℤ) := by
        exact_mod_cast (show v.fee i ≤ max 0 v.b by unfold fee;split_ifs <;> omega)
      have hn : 0 ≤ ((max 0 v.b:ℤ):ℝ) := by exact_mod_cast (le_max_left 0 v.b)
      have he := mul_le_mul_of_nonneg_right hh (mul_nonneg hv ht)
      have hf := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hv hu) hn
      simp only [major,hx,hc,Bool.false_eq_true,if_true,if_false,val_cons,val_nil,add_zero,
        Int.cast_mul,Int.cast_ofNat]
      linarith only [he,hf]
    · simp only [major,hx,hc,Bool.false_eq_true,if_false,val_cons,val_nil,add_zero,
        Int.cast_mul,Int.cast_abs,Int.cast_ofNat]
      have hv := v.word.two_abs b
      have he : |(v.fee i:ℝ)| ≤ |(v.b:ℝ)| := by
        unfold fee
        split_ifs <;> simp [hx] <;> contradiction
      have hn := mul_le_mul_of_nonneg_right he
        (le_trans (mul_nonneg zero_le_two (abs_nonneg _)) hv)
      linarith only [hidden_signed (a:=v.fee i) ht hu hv,hn]

def bill (w : List Witness) (i : ℕ) : Poly :=
  w.map fun v => (v.fee i,v.word)
def envelope (w : List Witness) := w.flatMap Witness.major

theorem envelope_ok (b : Bounds z) (w : List Witness) (i : ℕ) :
    4*val z (bill w i) ≤ val z (envelope w) := by
  induction w with
  | nil => simp [envelope,bill]
  | cons v w ih =>
    rw [show bill (v::w) i=(v.fee i,v.word)::bill w i from rfl,
      show envelope (v::w)=v.major++envelope w from rfl,val_cons,val_append,mul_add]
    exact add_le_add (v.upper b i) ih

end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.envelope_ok
