import Fork.Constraint

namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal Curve.Reserve
set_option maxHeartbeats 1500000

def capNum (small : Bool) : ℕ := if small then 191 else 79
def capDen (small : Bool) : ℕ := if small then 500 else 200
def extraNum (small : Bool) : ℕ := if small then 59 else 21
noncomputable def capValue (small : Bool) := (capNum small:ℝ)/capDen small

structure CoverCost where
  den : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

namespace CoverCost

def priceTest (k : CoverCost) (small : Bool) :=
  decide (0<k.den ∧
    2*(k.e*capDen small+capNum small*(k.a+k.b+k.c+k.d)) ≤ k.den*capDen small)

def estimate (k : CoverCost) :=
  Blend.add 16 (.mul 16 k.e k.den (.fixed 1))
    (.add 16 (.mul 16 k.a k.den (root 0))
    (.add 16 (.mul 16 k.b k.den (root 1))
    (.add 16 (.mul 16 k.c k.den (root 2)) (.mul 16 k.d k.den (root 3)))))

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {r : ℕ → V} {s : Stamp} {small : Bool} {k : CoverCost}

theorem aux {a b c d e α γ x y z u : ℝ} (hd : 0<γ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (ht : 0≤d)
    (he : 2*(e+α*(a+b+c+d)) ≤ γ)
    (hx : x ≤ α) (hy : y ≤ α) (hz : z ≤ α) (hu : u ≤ α) :
    e/γ*1+(a/γ*x+(b/γ*y+(c/γ*z+d/γ*u))) ≤ 1/2 := by
  apply le_of_mul_le_mul_left _ hd
  have hh (i j : ℝ) : γ*(i/γ*j)=i*j := by rw [← mul_assoc,mul_div_cancel₀ _ hd.ne']
  simp only [mul_add,hh]
  linarith only [he,mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
    mul_le_mul_of_nonneg_left hz hc,mul_le_mul_of_nonneg_left hu ht]

theorem sum_le (h : Scene G w r s (capValue small)) (hc : k.priceTest small=true) :
    tot G w r k.estimate ≤ 1/2 := by
  rw [priceTest,decide_eq_true_eq] at hc
  have hd := hc.1
  have hd' : 0 < (capDen small:ℝ) := by cases small <;> norm_num [capDen]
  have he : 2*((k.e:ℝ)+(capValue small)*(k.a+k.b+k.c+k.d:ℝ)) ≤ k.den := by
    have hu : 2*((k.e:ℝ)*capDen small+(capNum small:ℝ)*(k.a+k.b+k.c+k.d:ℝ)) ≤
        (k.den:ℝ)*capDen small := by exact_mod_cast hc.2
    apply le_of_mul_le_mul_right _ hd'
    rw [capValue]
    field_simp
    linarith only [hu]
  simp only [estimate,tot_add,tot_mul _ _ _ _ hd,tot_one h.sc.hw,Int.cast_natCast,
    tot_root G w r (by decide : 0<4),tot_root G w r (by decide : 1<4),
    tot_root G w r (by decide : 2<4),tot_root G w r (by decide : 3<4)]
  exact aux (by exact_mod_cast hd) (by positivity) (by positivity) (by positivity) (by positivity)
    he (h.sc.neighborhood _).le (h.sc.neighborhood _).le (h.sc.neighborhood _).le (h.sc.neighborhood _).le

end CoverCost

inductive Shield where
  | two (x y : Blend)
  | affine (k : CoverCost)

def Shield.pool (small : Bool) (x y : Blend) :=
  Blend.add 16 x (Blend.mul 16 (extraNum small) (capNum small) y)

def Shield.valid (s : Stamp) (small : Bool) (base rest : Blend) : Shield → Bool
  | .two x y =>
    (bounded s x && independent s x) && (bounded s y && independent s y) &&
      below s (.sub 16 base rest) (pool small x y)
  | .affine k =>
    k.priceTest small && below s (.sub 16 base rest) k.estimate

namespace Shield

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {r : ℕ → V} {s : Stamp} {small : Bool} {u : Shield} {x y : Blend}

theorem pool_le (h : Scene G w r s (capValue small))
    (hx : bounded s x=true) (hi : independent s x=true)
    (hy : bounded s y=true) (hj : independent s y=true) :
    tot G w r (pool small x y) ≤ 1/2 := by
  have hp : 0 < capNum small := by cases small <;> decide
  have a := h.cap hx hi
  have b := h.cap hy hj
  rw [pool,tot_add,tot_mul G w r _ hp]
  cases small <;> norm_num [capValue,capNum,capDen,extraNum] at * <;> linarith only [a,b]

theorem reserve (h : Scene G w r s (capValue small)) (hc : u.valid s small x y=true) :
    tot G w r x-tot G w r y ≤ 1/2 := by
  rw [← tot_sub]
  cases u with
  | two p q =>
    simp only [valid,Bool.and_eq_true] at hc
    exact (Finset.sum_le_sum (fun i _ => h.order hc.2 i)).trans
      (pool_le h hc.1.1.1 hc.1.1.2 hc.1.2.1 hc.1.2.2)
  | affine k =>
    simp only [valid,Bool.and_eq_true] at hc
    exact (Finset.sum_le_sum (fun i _ => h.order hc.2 i)).trans (CoverCost.sum_le h hc.1)

end Shield
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Shield.reserve
