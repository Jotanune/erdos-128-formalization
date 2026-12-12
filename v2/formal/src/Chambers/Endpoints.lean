import Chambers.Crossing
namespace L128.Bound23.Price.Chambers
open Erdos128 Universal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
universe u

def State.delta (z : State) (b : Bool) : ℝ := if b then 2*(z.m-z.h) else -2*z.h
def State.cost (z : State) (b : Bool) : ℝ := if b then z.p+2*z.j+z.k else z.p
def State.mass (z : State) (b : Bool) : ℝ := if b then 1/2-z.h-z.a else z.a
def State.rho (z : State) (s : Shape) : ℝ := (s.lo+s.gap*z.t)/10000

structure Endpoint (s : Shape) (z : State) (b : Bool) : Prop where
  light : z.delta b ≤ 0 → 2*target+(z.rho s-4*target)*(z.delta b)+
    2*target*(z.delta b)^2 ≤ z.cost b
  heavy : 0 ≤ z.delta b → 2*target+4*target*(z.delta b)+
    2*target*(z.delta b)^2 ≤ z.cost b
  keep : 0 ≤ z.delta b → ∀ (c : Bool) (x y : ℝ),
    0 ≤ (z.cost b-2*target)*x^2-4*target*z.delta b*x*y+
       2*target*z.delta b*(1-2*z.mass c)*y^2

theorem retain_form {a d p : ℝ} (hd : 0 ≤ d) (ha : a < 1/2)
    (hp : 2*target + 2*target/(1-2*a)*d ≤ p) (x y : ℝ) :
    0 ≤ (p-2*target)*x^2-4*target*d*x*y+2*target*d*(1-2*a)*y^2 := by
  have hc : 0 < 1-2*a := by linarith
  have hm := mul_le_mul_of_nonneg_right hp hc.le
  have ht : 0 ≤ target := by norm_num [target]
  have h₁ : 2*target*d ≤ (p-2*target)*(1-2*a) := by
    have H := div_mul_cancel₀ (2*target) hc.ne'
    linarith only [hm,congrArg (fun q => q*d) H]
  apply le_of_mul_le_mul_right _ hc
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg x),
    mul_nonneg (mul_nonneg (mul_nonneg (zero_le_two) ht) hd) (sq_nonneg (x-(1-2*a)*y))]

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
  {R : Stack V}

theorem Stack.Valid.portion_le (h : R.Valid G w) (b : Bool) :
    Subweight w (R.portion b) := by
  intro i
  cases b
  · exact ⟨h.pn i,(le_add_of_nonneg_right (h.un i)).trans (h.capacity i)⟩
  · exact ⟨add_nonneg (h.pn i) (h.un i),h.capacity i⟩

theorem Stack.Valid.part_le (h : R.Valid G w) (b c : Bool) :
    Subweight (R.portion b) (R.part c) := by
  intro i
  have hu := h.un i
  obtain ⟨hl,hr⟩ := h.part i
  cases b <;> cases c <;> simp only [Stack.portion,Stack.part,if_true,if_false,Bool.false_eq_true]
    <;> constructor <;> linarith

theorem Stack.part_mass (R : Stack V) (G : SimpleGraph V) (t x : ℝ) (b : Bool) :
    ∑ i,R.part b i=(R.state G t x).mass b := by
  cases b <;> simp only [Stack.part,State.mass,Stack.state,Stack.a,Stack.h,
    if_true,if_false,Bool.false_eq_true,sum_sub_distrib] <;> ring

theorem Stack.portion_mass (R : Stack V) (G : SimpleGraph V) (t x : ℝ) (b : Bool) :
    ∑ i,R.portion b i=(1+(R.state G t x).delta b)/2 := by
  cases b <;> simp only [Stack.portion,State.delta,Stack.state,Stack.h,Stack.m,
    if_true,if_false,Bool.false_eq_true,sum_add_distrib] <;> ring

theorem Stack.portion_cost (R : Stack V) (G : SimpleGraph V) (t x : ℝ) (b : Bool) :
    2*energy G (R.portion b)=(R.state G t x).cost b := by
  cases b
  · rfl
  · have H := energy_affine G R.P R.U 1
    simp only [one_mul,one_pow] at H
    change 2*energy G (fun i => R.P i+R.U i) =
      2*energy G R.P + 2*interaction G R.P R.U + 2*energy G R.U
    rw [H]
    ring

theorem Stack.Valid.endpoint (h : R.Valid G w) (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w target) (s : Shape) (x : ℝ) (b : Bool) :
    Endpoint s (R.state G (s.time (density G w)) x) b := by
  let t := s.time (density G w)
  let z := R.state G t x
  have h0 := h.portion_le b
  have h1 := R.portion_mass G t x b
  have h2 := R.portion_cost G t x b
  have h3 := Universal.Price.unmarked (b:=target) (B:=2*target) (C:=2*target)
    tf hw ce le_rfl h0 h1 (by norm_num [target]) (by norm_num [target])
  have hg : 0 < (s.gap:ℝ) := by unfold Shape.gap; split <;> norm_num
  have he : z.rho s = density G w := by
    change ((s.lo:ℝ)+s.gap*((10000*density G w-s.lo)/s.gap))/10000 = _
    rw [mul_div_cancel₀ _ hg.ne']
    ring
  change Endpoint s z b
  change 2*energy G (R.portion b)=z.cost b at h2
  have ht : 0 < target := by norm_num [target]
  constructor
  · intro hd
    rw [he,← h2]
    exact h3.light hd
  · intro hd
    rw [← h2]
    change 2*target+4*target*(z.delta b)+2*target*(z.delta b)^2 ≤ _
    have hh : 2*target+(4*target+2*target*z.delta b)*z.delta b ≤
        2*energy G (R.portion b) := h3.heavy hd
    linarith only [hh]
  · intro hd c u v
    have ha := h.part_le b c
    have hm := R.part_mass G t x c
    have hi := Universal.Price.independent_mass ce ht h0 ha (h.zero c) hm
    have hh := Universal.Price.retain ce ht h0 ha (h.zero c) hm h1 hd
    rw [← h2]
    exact retain_form hd hi hh u v

end
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.Stack.Valid.endpoint
