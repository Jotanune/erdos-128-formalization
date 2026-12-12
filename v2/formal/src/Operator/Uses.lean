import Operator.Projection
import Price.Check

/- The two endpoint vectors have already been computed from the actual
   observation law. A payment can retain an affine line, restrict it to a
   subinterval, or multiply it by 2t or 2(1-t) before restriction. -/
namespace L128.Bound23.Operator

open Universal Erdos128 Host Host.Plain Flags PSD Price Lanes Cover
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Axis reads only the two integral coordinates. No admissibility claim
    on a direct pricing rule is made or used here. -/
def coordinates (l h : ℕ) : Rule :=
  let emptyPoint : Point := ⟨0,⟨0,0,0,0,0,0,0⟩⟩
  ⟨l,h,0,0,0,emptyPoint,emptyPoint,none⟩

structure Use where
  address : ℕ
  factor : ℕ
  side : Bool

def Use.compare (y : Use) (z : Axis) (q : Quote) (x : Lanes.Term) (j : ℕ) : Bool :=
  let v (i : ℕ) := y.factor * readCell x i j
  let L := q.lower.signed j
  let R := q.upper.signed j
  if z.size = 2 then
    (v 0 == (if z.size = 2 ∧ z.gain = 1235 then 1235*L else L)) &&
    (v 1 == (if z.size = 2 ∧ z.gain = 1235 then 222*L+1013*R else R))
  else
    let l := if y.side then 0 else 2*L
    let m := if y.side then L else R
    let r := if y.side then 2*R else 0
    (v 0 == (if z.gain = 100 then 9*l+42*m+49*r else l)) &&
    (v 1 == (if z.gain = 100 then 30*m+70*r else m)) &&
    (v 2 == (if z.gain = 100 then 100*r else r))

def Use.accept (y : Use) (z : Axis) (s : Slab) (x : Lanes.Term) (qs : Array Quote) : Bool :=
  match qs[y.address]? with
  | none => false
  | some q => decide (0 < y.factor) && z.shape s (coordinates q.lo q.hi) &&
    each 410 (y.compare z q x)

def test (qs : Array Quote) (z : Axis) (s : Slab) : List Lanes.Term → List Use → Bool
  | [], [] => true
  | x::xs, y::ys => y.accept z s x qs && test qs z s xs ys
  | _, _ => false

universe u

noncomputable section

def gain (y : Use) (z : Axis) (t : ℝ) : ℝ :=
  z.gain * (if z.size = 2 then 1 else if y.side then 2*t else 2*(1-t))

variable {q : Quote} {z : Axis} {s : Slab} {x : Lanes.Term} {y : Use} {i : ℕ}
    {xs : List Lanes.Term} {ys : List Use} {qs : List Quote}

theorem use_price (h : z.shape s (coordinates q.lo q.hi) = true) (t : ℝ)
    (hy : y.compare z q x i = true) :
    (y.factor:ℝ)*nodeValue s x t i = gain y z (z.atTime t) * q.evaluate (z.atTime t) i := by
  by_cases hz : z.size = 2
  · simp only [Use.compare,hz,if_true,true_and,Bool.and_eq_true,beq_iff_eq] at hy
    simp only [gain,hz,if_true,mul_one,Quote.evaluate]
    exact Axis.pair h hz x t i (l:=q.lower.signed i) (r:=q.upper.signed i)
      (k:=y.factor) (by simpa only [hz,true_and] using hy.1) (by simpa only [hz,true_and] using hy.2)
  · have hn : z.size = 3 := by cases z <;> simp [Axis.size] at hz ⊢
    simp only [Use.compare,hz,if_false,Bool.and_eq_true,beq_iff_eq] at hy
    rw [Axis.triple h hn x t i (k:=y.factor)
      (l:=if y.side then 0 else 2*q.lower.signed i)
      (m:=if y.side then q.lower.signed i else q.upper.signed i)
      (r:=if y.side then 2*q.upper.signed i else 0) hy.1.1 hy.1.2 hy.2]
    cases he : y.side <;> simp [gain,hz,he,Quote.evaluate,polar,linear] <;> ring

theorem quote_paid (h : Approved.{u} qs) (he : y.accept z s x qs.toArray = true)
    {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : Holds s.support (density G w)) :
    0 ≤ valueAt s tf w x := by
  unfold Use.accept at he
  rw [List.getElem?_toArray] at he
  cases hq : qs[y.address]? with
  | none => rw [hq] at he;contradiction
  | some q =>
    rw [hq] at he
    simp only [Bool.and_eq_true,decide_eq_true_eq,each_iff] at he
    obtain ⟨⟨hk,hs⟩,hp⟩ := he
    have hh := hs
    simp only [Axis.shape,decide_eq_true_eq] at hh
    obtain ⟨ht,hu,he⟩ := Axis.in_range hs hr
    have H := h q (List.mem_of_getElem? hq) tf hw ce ht hu he
    let t := time s (density G w)
    have hg : 0 ≤ gain y z (z.atTime t) := by
      unfold gain
      apply mul_nonneg (Axis.gain_pos _).le
      split_ifs
      · exact zero_le_one
      · exact mul_nonneg (by norm_num) ht
      · exact mul_nonneg (by norm_num) (sub_nonneg.mpr hu)
    apply from_read tf w hh.1
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < y.factor by exact_mod_cast hk)
    refine (mul_nonneg hg H).trans_eq ?_
    unfold averaged
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < 410 := Finset.mem_range.mp hj
    rw [mul_left_comm (gain _ _ _),mul_left_comm (y.factor:ℝ),use_price hs _ (hp j hj')]

theorem use_all (h : Approved.{u} qs) (hc : test qs.toArray z s xs ys = true) :
    Paid.{u} s xs := by
  induction xs generalizing ys with
  | nil => intro _ _ _ _ _ _ _ _ _ hm;contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [test,Bool.and_eq_true] at hc
      intro _ _ _ _ tf hw ce hr a ha
      rcases List.mem_cons.mp ha with rfl|hm
      · exact quote_paid h hc.1 tf hw ce hr
      · exact ih hc.2 tf hw ce hr a hm

end

def belongs (s : Slab) (x : Lanes.Term) : Bool :=
  x.group == 4 &&
    if s.support.key = "Lower" ∨ s.support.key = "West" then decide (1672 ≤ x.ident ∧ x.ident < 2842)
    else if s.support.key = "UpperA" ∨ s.support.key = "UpperB" then decide (1002 ≤ x.ident ∧ x.ident < 1187)
    else if s.support.key = "Tail" then decide (1056 ≤ x.ident ∧ x.ident < 1266)
    else false

def Covers (s : Slab) (xs : List Lanes.Term) := Paid.{u} s (xs.filter (belongs s))

theorem Covers.append {s : Slab} {xs ys : List Lanes.Term}
    (a : Covers.{u} s xs) (b : Covers.{u} s ys) : Covers.{u} s (xs++ys) := by
  unfold Covers at *
  rw [List.filter_append]
  intro V _ G w tf hw ce hr x hx
  rcases List.mem_append.mp hx with hm|hm
  · exact a tf hw ce hr x hm
  · exact b tf hw ce hr x hm

theorem no_entries {s : Slab} {xs : List Lanes.Term}
    (h : xs.filter (belongs s) = []) : Covers.{u} s xs := by
  unfold Covers; rw [h]
  intro _ _ _ _ _ _ _ _ _ he;contradiction

end L128.Bound23.Operator

#print axioms L128.Bound23.Operator.use_price
#print axioms L128.Bound23.Operator.quote_paid
#print axioms L128.Bound23.Operator.use_all
