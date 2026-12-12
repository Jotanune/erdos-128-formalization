import Paths.Envelope

namespace L128.Paths.Digits
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


/- An integer polynomial represented at two arguments. The first index
bounds the sum of absolute coefficients. With B above that bound
evaluation at B detects a true polynomial identity. -/
inductive Rep (B : ℕ) (x : ℝ) : ℕ → ℤ → ℝ → Prop
 | zero (n : ℕ) : Rep B x n 0 0
 | next {n m : ℕ} {u : ℤ} {v : ℝ} (a : ℤ)
    (tail : Rep B x n u v) (cap : a.natAbs+n ≤ m) :
    Rep B x m (a+B*u) (a+x*v)

namespace Rep
variable {B n m : ℕ} {x p q : ℝ} {a b : ℤ}
theorem enlarge (hp : Rep B x n a p) (h : n ≤ m) : Rep B x m a p := by
  cases hp with
  | zero => exact .zero _
  | next z ht he => exact .next z ht (he.trans h)

theorem const (a : ℤ) : Rep B x a.natAbs a a := by
  simpa only [mul_zero,add_zero] using Rep.next (B:=B) (x:=x) a (.zero 0)
     (Nat.le_refl (a.natAbs+0))

theorem var (B : ℕ) (x : ℝ) : Rep B x 1 B x := by
  have hc : Rep B x 1 1 1 := by simpa using const (B:=B) (x:=x) 1
  simpa using Rep.next 0 hc (m:=1) (by decide)

theorem mulInt (z : ℤ) (hp : Rep B x n a p) :
    Rep B x (z.natAbs*n) (z*a) (z*p) := by
  induction hp with
  | zero => simp only [mul_zero]; exact .zero _
  | @next n m a p c _ he ih =>
    rw [show z*(c+B*a)=z*c+B*(z*a) by ring,
        show (z:ℝ)*(c+x*p)=↑(z*c)+x*(z*p) by push_cast;ring]
    apply Rep.next _ ih
    rw [Int.natAbs_mul,←Nat.mul_add]
    exact Nat.mul_le_mul_left _ he

theorem shift (hp : Rep B x n a p) :
    Rep B x n (B*a) (x*p) := by simpa using Rep.next 0 hp (m:=n) (by simp)

theorem add (hp : Rep B x n a p) (hq : Rep B x m b q) :
    Rep B x (n+m) (a+b) (p+q) := by
  induction hp generalizing m b q with
  | zero =>
    rw [zero_add,zero_add]
    exact hq.enlarge (Nat.le_add_left _ _)
  | @next n N a p c h he ih =>
    cases hq with
    | zero =>
      rw [add_zero,add_zero]
      exact (Rep.next c h he).enlarge (Nat.le_add_right _ _)
    | @next m M b q d h' he' =>
      rw [show c+B*a+(d+B*b)=c+d+B*(a+b) by ring,
          show (c:ℝ)+x*p+(d+x*q)=↑(c+d)+x*(p+q) by push_cast;ring]
      apply Rep.next _ (ih h')
      have hc := Int.natAbs_add_le c d
      omega

theorem mul (hp : Rep B x n a p) (hq : Rep B x m b q) :
    Rep B x (n*m) (a*b) (p*q) := by
  induction hp with
  | zero => rw [zero_mul,zero_mul];exact .zero _
  | @next n N a p c h he ih =>
    rw [show (c+B*a)*b=c*b+B*(a*b) by ring,
        show ((c:ℝ)+x*p)*q=c*q+x*(p*q) by ring]
    apply ((hq.mulInt c).add ih.shift).enlarge
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right _ he

theorem detect (hp : Rep B x n a p) (hb : n < B) (ha : a=0) : p=0 := by
  induction hp with
  | zero => rfl
  | @next n N a p c _ he ih =>
    have hd : (B:ℤ) ∣ c := ⟨-a,by rw [mul_neg];exact eq_neg_of_add_eq_zero_left ha⟩
    have hc : c=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast];omega)
    have hpos : (B:ℤ) ≠ 0 := (Int.natCast_pos.mpr (by omega : 0 < B)).ne'
    rw [hc,zero_add] at ha
    rw [hc,Int.cast_zero,ih (by omega) ((mul_eq_zero.mp ha).resolve_left hpos),mul_zero,zero_add]
end Rep

end L128.Paths.Digits
#print axioms L128.Paths.Digits.Rep.mul
#print axioms L128.Paths.Digits.Rep.detect
