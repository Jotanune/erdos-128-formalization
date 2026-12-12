import Price.Check
import Bound23.UpperA
import Bound23.Central

/-! The shorter central support lies in the support of the upper panel.
Its affine coordinate changes by the factor 9607/10130. The admissibility
of an upper row is invoked on its support, independently of its active
subinterval. Every signed coefficient and both original rates are tested. -/
namespace L128.Bound23.Price.Restrict
open Erdos128 Host Universal Universal.Terminal Cover Lanes
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u

def aligns (x y : Lanes.Term) (k j : ℕ) : Bool :=
  ((k:ℤ)*readCell x 0 j == 10130*readCell y 0 j) &&
  ((k:ℤ)*readCell x 1 j == 523*readCell y 0 j+9607*readCell y 1 j)

def equivalent (x y : Lanes.Term) (k : ℕ) : Bool :=
  decide (0 < k ∧ 0 < y.num ∧ 0 < y.den ∧ 0 < x.num ∧ 0 < x.den) && each 410 (aligns x y k)

def route (ys : List Lanes.Term) :
    List Lanes.Term → List (ℕ × ℕ) → Bool
  | [], [] => true
  | x::xs, (j,k)::ps =>
    match ys[j]? with
    | none => false
    | some y => equivalent x y k && route ys xs ps
  | _, _ => false

variable {x y : Lanes.Term} {k j : ℕ} {r : ℝ} {xs ys : List Lanes.Term} {ps : List (ℕ × ℕ)}

theorem inside (h : Holds Central.slab.support r) : Holds UpperA.slab.support r := by
  refine ⟨h.1,?_⟩
  have H := h.2
  change r ≤ ((157107/500000 : ℚ):ℝ) at H
  change r ≤ ((15763/50000 : ℚ):ℝ)
  push_cast at H ⊢
  linarith only [H]

theorem time_coordinate (r : ℝ) :
    time UpperA.slab r = 9607*time Central.slab r/10130 := by
  change (r-((59/200:ℚ):ℝ))/(((15763/50000:ℚ):ℝ)-((59/200:ℚ):ℝ))=
    9607*((r-((59/200:ℚ):ℝ))/(((157107/500000:ℚ):ℝ)-((59/200:ℚ):ℝ)))/10130
  push_cast
  ring

theorem congruence (ha : aligns x y k j = true) (r : ℝ) :
    (k:ℝ)*nodeValue Central.slab x (time Central.slab r) j =
    10130*nodeValue UpperA.slab y (time UpperA.slab r) j := by
  simp only [aligns,Bool.and_eq_true,beq_iff_eq] at ha
  have l : (k:ℝ)*readCell x 0 j = 10130*(readCell y 0 j:ℝ) := by exact_mod_cast ha.1
  have h : (k:ℝ)*readCell x 1 j = 523*(readCell y 0 j:ℝ)+9607*readCell y 1 j := by
    exact_mod_cast ha.2
  rw [two_nodes (by rfl),two_nodes (by rfl),time_coordinate,mul_add,mul_left_comm (k:ℝ),
    mul_left_comm (k:ℝ),l,h]
  ring

theorem transfer {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (tf : TriangleFree G) (hh : equivalent x y k = true)
    (hy : 0 ≤ valueAt UpperA.slab tf w y) : 0 ≤ valueAt Central.slab tf w x := by
  simp only [equivalent,Bool.and_eq_true,decide_eq_true_eq,each_iff] at hh
  obtain ⟨⟨hk,hn,hd,_,_⟩,hi⟩ := hh
  rw [read_value tf w y rfl] at hy
  have hp := nonneg_of_mul_nonneg_right hy (show 0 < (y.num:ℝ)/y.den by positivity)
  apply from_read tf w rfl
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < k by exact_mod_cast hk)
  refine (mul_nonneg (show (0:ℝ) ≤ 10130 by norm_num) hp).trans_eq ?_
  unfold averaged
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j < 410 := Finset.mem_range.mp hj
  rw [mul_left_comm (k:ℝ),congruence (hi j h),mul_left_comm (10130:ℝ)]

theorem restriction (p : Paid.{u} UpperA.slab ys) (h : route ys xs ps = true) :
    Paid.{u} Central.slab xs := by
  induction xs generalizing ps with
  | nil => intro _ _ _ _ _ _ _ _ _ h₀; contradiction
  | cons x xs ih =>
    cases ps with
    | nil => simp [route] at h
    | cons a ps =>
      obtain ⟨j,k⟩ := a
      rw [route] at h
      cases hy : ys[j]? with
      | none => rw [hy] at h;contradiction
      | some y =>
        rw [hy] at h
        simp only [Bool.and_eq_true] at h
        intro V _ G w tf hw ce hr t ht
        rcases List.mem_cons.mp ht with rfl|hs
        · exact transfer tf h.1 (p tf hw ce (inside hr) y (List.mem_of_getElem? hy))
        · exact ih h.2 tf hw ce hr t hs

end L128.Bound23.Price.Restrict
#print axioms L128.Bound23.Price.Restrict.restriction
#print axioms L128.Bound23.Price.Restrict.transfer
