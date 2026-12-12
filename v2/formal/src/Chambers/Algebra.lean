import Chambers.Feasible

/-! Exact sparse integers in the nine nonconstant symbols. A successful
comparison proves equality of the evaluated polynomials. Sorting merely
improves efficiency. Only identical exponent vectors can cancel. -/
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 1600000

structure Mon where
  h : ℕ := 0
  m : ℕ := 0
  a : ℕ := 0
  q : ℕ := 0
  t : ℕ := 0
  p : ℕ := 0
  j : ℕ := 0
  k : ℕ := 0
  x : ℕ := 0
  deriving Inhabited, DecidableEq

def o : Mon := {}
def h : Mon := {h := 1}
def m : Mon := {m := 1}
def a : Mon := {a := 1}
def q : Mon := {q := 1}
def t : Mon := {t := 1}
def p : Mon := {p := 1}
def j : Mon := {j := 1}
def k : Mon := {k := 1}
def x : Mon := {x := 1}

def Mon.times (u v : Mon) : Mon :=
  ⟨u.h+v.h,u.m+v.m,u.a+v.a,u.q+v.q,u.t+v.t,u.p+v.p,u.j+v.j,u.k+v.k,u.x+v.x⟩

def Mon.reduce (u : Mon) : Mon :=
  let n := min u.m u.x
  {u with h := u.h+n, m := u.m-n, x := u.x-n}

def Mon.code (u : Mon) : ℕ :=
  u.h+5*(u.m+5*(u.a+5*(u.q+5*(u.t+5*(u.p+5*(u.j+5*(u.k+5*u.x)))))))

noncomputable def Mon.val (u : Mon) (z : State) :=
  z.h^u.h*z.m^u.m*z.a^u.a*z.q^u.q*z.t^u.t*z.p^u.p*z.j^u.j*z.k^u.k*z.x^u.x

@[simp] theorem Mon.times_val (z : State) (u v : Mon) :
    (u.times v).val z = u.val z * v.val z := by
  simp only [Mon.times,Mon.val,pow_add]
  ring

theorem Mon.reduce_val (z : State) (u : Mon) (hz : z.m*z.x=z.h) :
    u.reduce.val z = u.val z := by
  let n := min u.m u.x
  have hm : z.m ^ n * z.m ^ (u.m-n) = z.m^u.m := by
    rw [← pow_add,Nat.add_sub_of_le (min_le_left u.m u.x)]
  have hx : z.x ^ n * z.x ^ (u.x-n) = z.x^u.x := by
    rw [← pow_add,Nat.add_sub_of_le (min_le_right u.m u.x)]
  simp only [reduce,Mon.val,pow_add]
  rw [← hz,mul_pow,← hm,← hx]
  unfold n
  ring

abbrev Poly := List (ℤ × Mon)
def constant (c : ℤ) : Poly := [(c,o)]
def oneTerm (c : ℤ) (u : Mon) : Poly := [(c,u)]
def mult (u v : Poly) : Poly :=
  u.flatMap fun i => v.map fun r => (i.1*r.1,i.2.times r.2)
def scaled (n : ℤ) (u : Poly) : Poly := u.map fun i => (n*i.1,i.2)
def compress (u : Poly) := u.map fun i => (i.1,i.2.reduce)
def sq (u : Poly) := mult u u

noncomputable def val (z : State) (u : Poly) :=
  (u.map fun i => (i.1:ℝ)*i.2.val z).sum

@[simp] theorem val_nil (z : State) : val z [] = 0 := rfl
@[simp] theorem val_cons (z : State) (c : ℤ) (u : Mon) (xs : Poly) :
    val z ((c,u)::xs) = c*u.val z+val z xs := by
  simp only [val,List.map_cons,List.sum_cons]

@[simp] theorem val_append (z : State) (u v : Poly) :
    val z (u++v) = val z u + val z v := by
  simp only [val,List.map_append,List.sum_append]

@[simp] theorem val_mult (z : State) (u v : Poly) :
    val z (mult u v) = val z u*val z v := by
  induction u with
  | nil => simp [mult]
  | cons u us ih =>
    obtain ⟨b,U⟩ := u
    rw [val_cons,add_mul,← ih,show mult ((b,U)::us) v =
        (v.map (fun i => (b*i.1,U.times i.2))) ++ mult us v by rfl,val_append]
    congr 1
    clear ih
    induction v with
    | nil => simp
    | cons l ls ih =>
      obtain ⟨c,L⟩ := l
      rw [List.map_cons,val_cons,val_cons,ih,Mon.times_val,Int.cast_mul]
      ring

@[simp] theorem val_scale (z : State) (n : ℤ) (u : Poly) :
    val z (scaled n u) = n*val z u := by
  induction u with
  | nil => simp [scaled]
  | cons u us ih =>
    obtain ⟨c,U⟩ := u
    rw [show scaled n ((c,U)::us) = (n*c,U)::scaled n us from rfl,
      val_cons,val_cons,ih,Int.cast_mul]
    ring

@[simp] theorem val_sq (z : State) (u : Poly) : val z (sq u) = val z u ^ 2 := by
  rw [sq,val_mult,pow_two]

theorem val_compress {z : State} (h : z.m*z.x=z.h) (u : Poly) :
    val z (compress u) = val z u := by
  simp only [val,compress,List.map_map,Function.comp_def,Mon.reduce_val z _ h]

def cancel (u : Mon) (c : ℤ) : Poly → Bool
  | [] => c == 0
  | (n,v)::xs =>
    if u = v then cancel u (c+n) xs else c == 0 && cancel v n xs

def comparePoly (f g : Poly) : Bool :=
  cancel o 0 ((f ++ scaled (-1) g).mergeSort fun u v => u.2.code ≤ v.2.code)

theorem cancel_ok (z : State) (u : Mon) (c : ℤ) (xs : Poly)
    (hc : cancel u c xs = true) : c*u.val z + val z xs = 0 := by
  induction xs generalizing u c with
  | nil => simp [cancel] at hc; simp [hc]
  | cons y ys ih =>
    obtain ⟨n,v⟩ := y
    rw [cancel] at hc
    rw [val_cons]
    split at hc
    · subst v
      have hh := ih u _ hc
      rw [Int.cast_add] at hh
      linarith only [hh]
    · simp only [Bool.and_eq_true,beq_iff_eq] at hc
      simpa only [hc.1,Int.cast_zero,zero_mul,zero_add] using
        (show (0:ℝ)*u.val z+((n:ℝ)*v.val z+val z ys)=0 by rw [ih v n hc.2];ring)

theorem comparePoly_ok (z : State) {f g : Poly} (h : comparePoly f g = true) :
    val z f = val z g := by
  let l := f ++ scaled (-1) g
  let le : (ℤ × Mon) → (ℤ × Mon) → Bool := fun u v => u.2.code ≤ v.2.code
  have h₀ : ((0:ℤ):ℝ)*o.val z + val z (l.mergeSort le) = 0 := cancel_ok z o 0 _ h
  have he : val z (l.mergeSort le) = val z l :=
    ((List.mergeSort_perm l le).map (fun i : ℤ × Mon => (i.1:ℝ)*i.2.val z)).sum_eq
  rw [he] at h₀
  simp only [l,val_append,val_scale,Int.cast_neg,Int.cast_one,Int.cast_zero,zero_mul] at h₀
  linarith only [h₀]

end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.comparePoly_ok
