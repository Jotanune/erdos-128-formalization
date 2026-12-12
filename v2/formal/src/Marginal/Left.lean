import Marginal.Fee

/- Below the first anchor the compensation has a definite sign. No
   extrapolation of a line beyond its validity interval is used. -/
namespace L128.Bound23.Price.Left
open Erdos128 Host Host.Plain Flags Universal Universal.Terminal Lanes Cover Bank
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {s : Slab} {x : Lanes.Term} {t : Layout} {ms : Records} {q : Rule}
    {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {a : Anchor}

theorem left_price {f : Field} (hf : f.Valid) (hq : q.test = true) (hI : q.inner = none)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : density G w ≤ (q.lo:ℝ)/10000) : 0 ≤ f.rooted G w q 0 := by
  have hh (r : ℕ → V) : 0 ≤ f.cost G w r q.left := by
    have H := Weighting.bounds hf.2 f.dim (push w (f.index G r)) (imbalance (f.portion G w r))
    simp only [Rule.test,Bool.and_eq_true] at hq
    have hx := hq.1.1.2
    have hc := Point.graph (Point.accepted hx) tf hw ce (Field.buy hf.1 G hw r)
      (balance_mass _) r H.1 H.2
    rw [Point.location hx (by norm_num)] at hc
    push_cast at hc
    exact (mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg (le_max_right _ _) H.1)).trans hc
  rw [Field.rooted,dif_pos (Field.totals hf.1).2.1]
  apply Finset.sum_nonneg
  intro r _
  apply mul_nonneg ((normalized_iid hw _).1 r)
  dsimp only
  split_ifs
  · simpa only [Rule.eval,hI,linear,sub_zero,one_mul,zero_mul,add_zero] using
      hh (fun j => r ⟨j%f.roots,Nat.mod_lt _ (Field.totals hf.1).2.1⟩)
  · exact le_rfl

theorem left_sum {k : ℕ} (hc : Statistics 0 410 t ms) (hq : q ∈ direct)
    (hI : q.inner = none) (ha : a.verified t q.f k q.left = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : density G w ≤ (q.lo:ℝ)/10000) :
    0 ≤ ∑ j ∈ Finset.range book8.size, (plain tf).P w j * (a.fee (ms j):ℝ) := by
  have H := left_price (table_ok q.f) (direct_ok hq) hI tf hw ce hr
  have h₁ := mul_nonneg (show (0:ℝ) ≤ 40320 by norm_num) H
  rw [← permutation_receipt tf hw (table_ok q.f).1 (act_attached hq)] at h₁
  refine (mul_nonneg (show (0:ℝ) ≤ (k:ℝ)*(4*((table q.f).g:ℝ)^2) by positivity) h₁).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hp,he⟩ := realization hc ha (i:=j) (Finset.mem_range.mp hj)
  rw [trace (direct_ok hq) (act_attached hq) (table_ok q.f).1 hp,he,mul_left_comm]
  simp only [Rule.eval,hI,linear,sub_zero,one_mul,zero_mul,add_zero]

structure Card where
  rule : ℕ
  plan : Anchor
  denom : ℕ
  factor : ℕ

def Card.test (c : Card) (t : Layout) (ms : Records) (s : Slab) (x : Lanes.Term) (i : ℕ) :=
  match readRule c.rule with
  | none => false
  | some q =>
    !(q.inner.isSome) && decide (0 < c.factor ∧ s.support.hi ≤ (q.lo:ℚ)/10000) &&
    c.plan.verified t q.f c.denom q.left &&
    each 410 fun j => c.plan.fee (ms j) == c.factor * readCell x i j

def valid (t : Layout) (ms : Records) (cards : List Card) (s : Slab) (x : Lanes.Term) :=
  each s.panel.nodes fun i =>
    (each 410 fun j => readCell x i j == 0) || cards.any (fun c => c.test t ms s x i)

theorem one {c : Card} {i : ℕ} (hc : Statistics 0 410 t ms)
    (ht : c.test t ms s x i = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : Holds s.support (density G w)) :
    0 ≤ bill tf w x i := by
  unfold Card.test at ht
  cases hR : readRule c.rule with
  | none => rw [hR] at ht;contradiction
  | some q =>
    simp only [hR,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,each_iff,beq_iff_eq] at ht
    obtain ⟨⟨⟨hi,hp,hl⟩,ha⟩,hm⟩ := ht
    have hq : q ∈ direct := by
      rw [readRule,List.getElem?_toArray] at hR
      exact List.mem_of_getElem? hR
    have hi' : q.inner = none := by cases he : q.inner <;> simp [he] at hi ⊢
    have hx : (s.support.hi:ℝ) ≤ (((q.lo:ℚ)/10000:ℚ):ℝ) := Rat.cast_le.mpr hl
    push_cast at hx
    have hr' : density G w ≤ (q.lo:ℝ)/10000 := hr.2.trans hx
    apply single_scaled tf w (k:=c.factor) (by exact_mod_cast hp) _
      (left_sum hc hq hi' ha tf hw ce hr')
    intro j hj
    rw [hm j hj];push_cast;rfl

theorem usable {cards : List Card} (hc : Statistics 0 410 t ms)
    (hs : s.panel.hosts = 410) (hb : s.support.lo < s.support.hi)
    (h : valid t ms cards s x = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : Holds s.support (density G w)) :
    0 ≤ valueAt s tf w x := by
  apply single_nodes tf w hs hb hr
  intro i hi
  have h' := each_iff.mp h i hi
  simp only [Bool.or_eq_true,List.any_eq_true] at h'
  rcases h' with hz | ⟨c,_,ht⟩
  · unfold bill
    exact le_of_eq (Finset.sum_eq_zero fun j hj => by
      rw [beq_iff_eq.mp (each_iff.mp hz j (Finset.mem_range.mp hj)),Int.cast_zero,mul_zero]).symm
  · exact one hc ht tf hw ce hr

end L128.Bound23.Price.Left
#print axioms L128.Bound23.Price.Left.left_price
#print axioms L128.Bound23.Price.Left.left_sum
#print axioms L128.Bound23.Price.Left.usable
