import Chambers.Endpoints
namespace L128.Bound23.Price.Chambers
open Erdos128 Universal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
universe u

structure Bounds (z : State) : Prop where
  hl : -(1/2) ≤ z.h
  hu : z.h ≤ 1/2
  m : 0 ≤ z.m
  a : 0 ≤ z.a
  ac : z.a ≤ 1/2
  ql : -1 ≤ z.q
  qr : z.q ≤ 1
  t : 0 ≤ z.t
  tc : z.t ≤ 1
  p : 0 ≤ z.p
  j : 0 ≤ z.j
  k : 0 ≤ z.k
  pc : z.p ≤ (1/2-z.h)^2/2
  kc : z.k ≤ z.m^2/2
  jc : z.j ≤ (1/2-z.h)*z.m
  cap : z.m ≤ 1/2+z.h
  x : 0 ≤ z.x
  xc : z.x ≤ 1

structure Feasible (s : Shape) (z : State) (i : ℕ) : Prop extends Bounds z where
  zone : i ≤ 2
  above : i = 0 → z.h ≤ 0
  below : i = 2 → z.m ≤ z.h
  match_quota : i = 1 → z.m*z.x = z.h
  gates : ∀ b, Endpoint s z b
  test : i = 1 → 2*target ≤ z.p+2*z.x*z.j+z.x^2*z.k
  more : i = 1 → s.west = false → Crossing z

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
  {R : Stack V}

theorem Stack.Valid.cross_bounds (h : R.Valid G w) :
    0 ≤ R.j G ∧ R.j G ≤ (∑ i,R.P i)*(∑ i,R.U i) := by
  let f (i j : V) := if G.Adj i j then R.P i * R.U j+R.U i * R.P j else 0
  change 0 ≤ (∑ i,∑ j, f i j)/2 ∧ (∑ i,∑ j, f i j)/2 ≤ _
  constructor
  · apply div_nonneg _ (by norm_num)
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    unfold f
    split
    · exact add_nonneg (mul_nonneg (h.pn i) (h.un j)) (mul_nonneg (h.un i) (h.pn j))
    · exact le_rfl
  · have H : (∑ i,∑ j, f i j) ≤ (∑ i, ∑ j, (R.P i * R.U j+R.U i * R.P j)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      unfold f
      split
      · exact le_rfl
      · exact add_nonneg (mul_nonneg (h.pn i) (h.un j)) (mul_nonneg (h.un i) (h.pn j))
    simp only [sum_add_distrib,← mul_sum,← sum_mul] at H
    linarith only [H]

theorem Stack.Valid.bounds (h : R.Valid G w) (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w target) {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : Bounds (R.state G t x) := by
  have P := sum_nonneg (s:=univ) (fun i _ => h.pn i)
  have U := sum_nonneg (s:=univ) (fun i _ => h.un i)
  have A := sum_nonneg (s:=univ) (fun i _ => (h.part i).1)
  have ac := Universal.Price.independent_mass ce (show 0 < target by norm_num [target])
    (h.portion_le false) (h.part_le false false) (h.zero false)
    (show ∑ i,R.part false i=∑ i,R.A i from rfl)
  have pu := sum_le_sum (s:=univ) (fun i _ => h.capacity i)
  rw [sum_add_distrib,hw.2] at pu
  have l := sum_le_sum (s:=univ) (fun i _ => h.ql i)
  have u := sum_le_sum (s:=univ) (fun i _ => h.qr i)
  rw [sum_neg_distrib,hw.2] at l
  rw [hw.2] at u
  obtain ⟨j0,jc⟩ := h.cross_bounds
  refine ⟨?_,?_,U,A,ac.le,l,u,ht,ht',?_,j0,?_,?_,?_,?_,?_,hx,hx'⟩
  · simp only [Stack.state,Stack.h];linarith only [U, pu]
  · simp only [Stack.state,Stack.h];linarith only [P]
  · exact mul_nonneg zero_le_two (energy_nonneg G h.pn)
  · exact mul_nonneg zero_le_two (energy_nonneg G h.un)
  · simp only [Stack.state,Stack.h,Stack.p]
    linarith only [weighted_mantel G tf R.P h.pn]
  · simp only [Stack.state,Stack.m,Stack.k]
    linarith only [weighted_mantel G tf R.U h.un]
  · simpa only [Stack.state,Stack.h,Stack.m,sub_sub_cancel] using jc
  · simp only [Stack.state,Stack.m,Stack.h];linarith only [pu]

theorem Stack.Valid.chamber (h : R.Valid G w) (s : Shape)
    (bcl : s.west = false → Selection.Partitions.{u}) (tf : TriangleFree G)
    (hw : Normalized w) (ce : NoCheapHalf G w target)
    (ht : 0 ≤ s.time (density G w)) (ht' : s.time (density G w) ≤ 1) :
    ∃ (i : ℕ) (x : ℝ), Feasible s (R.state G (s.time (density G w)) x) i := by
  by_cases a : R.h ≤ 0
  · exact ⟨0,0,h.bounds tf hw ce ht ht' le_rfl zero_le_one,by decide,fun _ => a,
      by simp,by simp,h.endpoint tf hw ce s 0,by simp,by simp⟩
  by_cases b : R.m ≤ R.h
  · exact ⟨2,0,h.bounds tf hw ce ht ht' le_rfl zero_le_one,by decide,by simp,
      fun _ => b,by simp,h.endpoint tf hw ce s 0,by simp,by simp⟩
  have ha := lt_of_not_ge a
  have hb := lt_of_not_ge b
  have hm := ha.trans hb
  let x := R.h/R.m
  have hx : 0 ≤ x := div_nonneg ha.le hm.le
  have hu : x ≤ 1 := (div_le_one hm).mpr hb.le
  have he : x*R.m=R.h := div_mul_cancel₀ _ hm.ne'
  exact ⟨1,x,h.bounds tf hw ce ht ht' hx hu, by decide, by simp,by simp,
    fun _ => (mul_comm _ _).trans he, h.endpoint tf hw ce s x, fun _ => h.hit ce hx hu he,
    fun _ hw' => h.cross (bcl hw') tf ce _ ha.le hb.le hx hu he⟩

end
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.Stack.Valid.chamber
