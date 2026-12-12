import Chambers.Receipts
import Universal.Moments

/-! Pair moments under independent sampling with replacement. -/
namespace L128.Bound23.Price.Chambers
open Erdos128 Host Flags Universal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
  {s : Shape}

def observation (s : Shape) (G : SimpleGraph V) (r : ℕ → V) (u : V × V) : Pair :=
  s.pair (rootMask s.roots G r u.1) (rootMask s.roots G r u.2) (decide (G.Adj u.1 u.2))

def estimate (s : Shape) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (x : ℝ) :=
  (stack s G w r).state G (s.time (density G w)) x

def center (s : Shape) (G : SimpleGraph V) (r : ℕ → V) (a : ℕ) (u : V) : ℝ :=
  s.value (tag s G r u) a

def toll (s : Shape) : ℝ := 2*(s.d:ℝ)^2*s.gap

def wireEdge (G : SimpleGraph V) (u : V × V) : ℝ := (decide (G.Adj u.1 u.2)).toNat

def contact (s : Shape) (G : SimpleGraph V) (r : ℕ → V) (A B : Profile → ℤ)
    (u : V × V) : ℝ :=
  wireEdge G u * ((A (tag s G r u.1):ℝ)*B (tag s G r u.2)
    + (B (tag s G r u.1):ℝ)*A (tag s G r u.2))

lemma weight_sum (hs : s.Valid) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V)
    (A : Profile → ℤ) :
    lawMean w (fun v => (A (tag s G r v):ℝ)) = s.d * ∑ v,weight s G w r A v := by
  have hd : (s.d:ℝ) ≠ 0 := by exact_mod_cast hs.pos.ne'
  rw [lawMean,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  unfold weight
  field_simp

lemma center_sum (hs : s.Valid) (hw : Normalized w) (G : SimpleGraph V) (r : ℕ → V)
    (x : ℝ) (a : ℕ) :
    lawMean w (center s G r a) = s.d * (letter a).val (estimate s G w r x) := by
  match a with
  | 0 | _+5 =>
    change lawMean w (fun _ => ((s.d:ℤ):ℝ)) = s.d * o.val _
    rw [lawMean_const hw,eval_o,Int.cast_natCast,mul_one]
  | 1 =>
    have H : center s G r 1 = fun v => (s.half:ℝ) - (tag s G r v).P := by
      funext v
      simp only [center,Shape.value,Int.cast_sub,Int.cast_natCast]
    rw [H,lawMean_sub,lawMean_const hw,weight_sum hs G w r Profile.P]
    change s.half - (s.d:ℝ) * (∑ v,weight s G w r Profile.P v) = s.d * h.val _
    rw [eval_h]
    simp only [estimate,Stack.state,Stack.h,stack,Shape.d,Nat.cast_mul,Nat.cast_ofNat]
    ring
  | 2 =>
    rw [letter,eval_m]
    exact weight_sum hs G w r Profile.U
  | 3 =>
    rw [letter,eval_a]
    exact weight_sum hs G w r Profile.A
  | 4 =>
    rw [letter,eval_q]
    exact weight_sum hs G w r Profile.Q

lemma wireEdge_sum (G : SimpleGraph V) (w : V → ℝ) :
    lawMean (Flags.productLaw w w) (wireEdge G) = density G w := by
  unfold lawMean density energy
  rw [Fintype.sum_prod_type, mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : G.Adj i j <;> simp [Flags.productLaw,wireEdge,e]

lemma contact_sum (hs : s.Valid) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V)
    (A B : Profile → ℤ) :
    lawMean (Flags.productLaw w w) (contact s G r A B) =
      2*(s.d:ℝ)^2 * interaction G (weight s G w r A) (weight s G w r B) := by
  have hd : (s.d:ℝ) ≠ 0 := by exact_mod_cast hs.pos.ne'
  unfold lawMean interaction
  rw [Fintype.sum_prod_type,mul_comm (2:ℝ),mul_assoc,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : G.Adj i j
  · simp [Flags.productLaw,contact,wireEdge,e,weight]
    field_simp
    <;> ring
  · simp [Flags.productLaw,contact,wireEdge,e]

end
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.contact_sum
#print axioms L128.Bound23.Price.Chambers.center_sum
