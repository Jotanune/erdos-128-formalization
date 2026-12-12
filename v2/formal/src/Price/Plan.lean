import Price.Axis
namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags Bank Lanes Universal Universal.Terminal Cover
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Plan where
  rule : ℕ
  scale : ℕ
  factor : ℕ
  left : Anchor
  right : Anchor
  middle : Anchor

def Plan.applies (y : Plan) (t : Layout) (z : Axis) (s : Slab) (q : Rule) : Bool :=
  decide (0 < y.scale ∧ 0 < y.factor) && z.shape s q &&
  y.left.verified t q.f y.scale q.left && y.right.verified t q.f y.scale q.right &&
    match q.inner with
    | none => z.size == 2
    | some (_,_,p) => (z.size == 3) && y.middle.verified t q.f y.scale p

def Plan.compare (y : Plan) (z : Axis) (q : Rule) (x : Lanes.Term) (m : Lines) (j : ℕ) : Bool :=
  let v (i : ℕ) := y.factor * readCell x i j
  let L := y.left.fee m
  let R := y.right.fee m
  match q.inner with
  | none => (v 0 == (if z.size = 2 ∧ z.gain = 1235 then 1235*L else L)) &&
            (v 1 == (if z.size = 2 ∧ z.gain = 1235 then 222*L+1013*R else R))
  | some (a,c,_) =>
    let l := 2*a*L
    let h := ((a:ℤ)+c)*y.middle.fee m
    let r := 2*c*R
    (v 0 == (if z.gain = 100 then 9*l+42*h+49*r else l)) &&
    (v 1 == (if z.gain = 100 then 30*h+70*r else h)) &&
    (v 2 == (if z.gain = 100 then 100*r else r))

noncomputable section
variable {q : Rule} {z : Axis} {s : Slab} {x : Lanes.Term}
  {t : Layout} {ms : Records} {y : Plan} {j : ℕ}

def scaling (z : Axis) (q : Rule) (y : Plan) : ℝ :=
  z.gain * (y.scale * (4*((table q.f).g:ℝ)^2))

theorem plans (hq : q ∈ direct) (hc : Statistics 0 410 t ms) (h : y.applies t z s q = true)
    (hj : j < 410) (hy : y.compare z q x (ms j) j = true) (p : ℝ) :
    (y.factor:ℝ)*nodeValue s x p j =
      scaling z q y * coefficient (table q.f) q (z.atTime p) j := by
  simp only [Plan.applies,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_,hs⟩,hl⟩,hr⟩,hm⟩ := h
  obtain ⟨hg,hL⟩ := realization hc hl hj
  have hR := (realization hc hr hj).2
  rw [trace (direct_ok hq) (act_attached hq) (table_ok q.f).1 hg,Rule.eval]
  unfold Plan.compare at hy
  cases hI : q.inner with
  | none =>
    rw [hI,beq_iff_eq] at hm
    simp only [hI,Bool.and_eq_true,beq_iff_eq] at hy
    rw [Axis.pair hs hm x p j (l:=y.left.fee (ms j)) (r:=y.right.fee (ms j))
      (k:=y.factor) hy.1 hy.2,hL,hR]
    unfold scaling linear
    ring
  | some v =>
    obtain ⟨a,c,u⟩ := v
    rw [hI,Bool.and_eq_true,beq_iff_eq] at hm
    have hM := (realization hc hm.2 hj).2
    simp only [hI,Bool.and_eq_true,beq_iff_eq] at hy
    rw [Axis.triple hs hm.1 x p j (l:=2*a*y.left.fee (ms j)) (r:=2*c*y.right.fee (ms j))
      (m:=((a:ℤ)+c)*y.middle.fee (ms j)) (k:=y.factor) hy.1.1 hy.1.2 hy.2]
    push_cast
    rw [hL,hM,hR]
    unfold scaling polar
    ring

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

theorem nonnegative (hq : q ∈ direct) (hc : Statistics 0 410 t ms)
    (h : y.applies t z s q = true) (hy : ∀ j < 410, y.compare z q x (ms j) j = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : Holds s.support (density G w)) :
    0 ≤ valueAt s tf w x := by
  have h₀ := h
  simp only [Plan.applies,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨⟨⟨hk,hf⟩,hs⟩,_⟩,_⟩,_⟩ := h₀
  have his : s.panel.hosts = 410 := by
    simp only [Axis.shape,decide_eq_true_eq] at hs
    exact hs.1
  obtain ⟨ht,hu,he⟩ := Axis.in_range hs hr
  have H := direct_coefficients hq tf hw ce ht hu he
  have hg := (Field.totals (table_ok q.f).1).1
  have hw' : 0 ≤ scaling z q y := mul_nonneg (Axis.gain_pos _).le (by positivity)
  apply from_read tf w his
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < y.factor by exact_mod_cast hf)
  refine (mul_nonneg hw' H).trans_eq ?_
  unfold averaged
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < 410 := Finset.mem_range.mp hj
  rw [mul_left_comm (scaling z q y),mul_left_comm (y.factor:ℝ),plans hq hc h hj' (hy j hj')]

end
end L128.Bound23.Price
#print axioms L128.Bound23.Price.plans
#print axioms L128.Bound23.Price.nonnegative
