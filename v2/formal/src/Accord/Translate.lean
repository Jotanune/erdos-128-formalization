import Accord.Plane

/- The physical value uses the numerators and signed multipliers of
the same entries as the terminal ceiling calculation. -/
namespace L128.Bound23.Lanes.Accord
open Erdos128 Host Host.Plain Universal Universal.Terminal Universal.Nodes
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {b : Board} {s : Slab} {x : Term} {i j g : ℕ}

def Side.eval (b : Board) (tf : TriangleFree G) (w : V → ℝ) (v : Side) :=
  mean tf w (b.col v.key v.joint) * v.a + v.c

def Plane.eval (b : Board) (tf : TriangleFree G) (w : V → ℝ) (f : Plane) :=
  f.plus.eval b tf w - f.minus.eval b tf w

def atDensity (s : Slab) (r : ℝ) := (r-s.support.lo)/(s.support.hi-s.support.lo)

theorem Side.projection {v : Side} (h : v.small = true) (b : Board)
    (tf : TriangleFree G) (hw : Normalized w) :
    mean tf w (v.word b) = v.eval b tf w := by
  calc
    _ = ∑ j ∈ Finset.range book8.size, ((plain tf).P w j *
       (digit (b.col v.key v.joint) j:ℝ) * v.a + (plain tf).P w j * v.c) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Side.bounds h b (Finset.mem_range.mp hj)).1]
      push_cast
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,mean_const tf hw,one_mul]
      rfl

theorem Plane.projection {f : Plane} (hp : f.plus.small = true) (hm : f.minus.small = true)
    (b : Board) (tf : TriangleFree G) (hw : Normalized w) :
    ∑ j ∈ Finset.range book8.size, (plain tf).P w j * f.atHost b j =
      f.eval b tf w := by
  simp only [atHost,mul_sub,Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (Side.projection hp b tf hw) (Side.projection hm b tf hw)

theorem Plane.zero_eval (b : Board) (tf : TriangleFree G) (w : V → ℝ) :
    Plane.zero.eval b tf w = 0 := by
  simp only [eval,zero,sub_self]

theorem Plane.flip_eval (b : Board) (tf : TriangleFree G) (w : V → ℝ) (f : Plane) :
    f.flip.eval b tf w = -f.eval b tf w := by
  simp only [flip,eval,neg_sub]

theorem host_charge {f : Plane} (hs : s.panel.hosts = book8.size)
    (hg : 0 < g) (hu : g < divisorMax) (hd : 0 < x.den)
    (hi : i < s.panel.nodes) (hj : j < book8.size) (h : align b s x i g f = true) :
    contribution s x i j = ((x.multiplier:ℝ)/(x.den*g)) * f.atHost b j := by
  rw [← align_sound hs hu hi hj h,contribution,Term.charged,Int.cast_mul]
  have hg' : (g:ℝ) ≠ 0 := by positivity
  have hd' : (x.den:ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

def bill (b : Board) (s : Slab) (tf : TriangleFree G) (w : V → ℝ) (F : ℕ → Plane) :=
  ∑ i ∈ Finset.range s.panel.nodes,
    prob (s.panel.nodes-1) (atDensity s (density G w)) i * (F i).eval b tf w

theorem translate {F : ℕ → Plane} (hs : s.panel.hosts = book8.size)
    (hg : 0 < g) (hu : g < divisorMax) (hd : 0 < x.den)
    (h : ∀ i < s.panel.nodes, align b s x i g (F i) = true)
    (tf : TriangleFree G) (hw : Normalized w) :
    valueAt s tf w x = ((x.multiplier:ℝ)/(x.den*g)) * bill b s tf w F := by
  rw [valueAt,Ceiling.total,bill,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have H := h i hi'
  simp only [align,Bool.and_eq_true] at H
  rw [hs,← Plane.projection H.1.1 H.1.2 b tf hw,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [host_charge hs hg hu hd hi' (Finset.mem_range.mp hj) (h i hi')]
  unfold weights mix atDensity
  ring

end
end L128.Bound23.Lanes.Accord
#print axioms L128.Bound23.Lanes.Accord.translate

