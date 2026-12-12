import Bound23.CheckPanel

/- A common entry point for physical rows. The comparison reads the
   primitive signed ordinate, including the multiplier's sign, directly
   from the very same word used by the directed-rounding certificate. -/
namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Universal Universal.Terminal Cover Ceiling Lanes
set_option exponentiation.threshold 512
set_option maxHeartbeats 1300000

def readCell (x : Lanes.Term) (i j : ℕ) : ℤ :=
  (offset:ℤ) - ((x.word >>> (bits*(i*410+j))) &&& (Vmax-1) : ℕ)

theorem read_at (x : Lanes.Term) (s : Slab) {i j : ℕ} (hs : s.panel.hosts = 410)
    (hi : i < s.panel.nodes) (hj : j < 410) :
    x.value (cells s) (coord s i j) = readCell x i j := by
  have hc := coord_lt (s:=s) hi (show j < s.panel.hosts by omega)
  rw [Term.value,Term.inputs,cut]
  have repr (x i : ℕ) : digit x i = (x >>> (bits*i)) &&& (2^bits-1) := by
    rw [digit,base,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  rw [repr,Nat.shiftRight_and_distrib,Nat.and_assoc,← repr,mask,broadcast hc (by decide +kernel)]
  rw [coord,hs];rfl

noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {s : Slab} {x : Lanes.Term}

def time (s : Slab) (r : ℝ) : ℝ := (r-s.support.lo)/(s.support.hi-s.support.lo)

def nodeValue (s : Slab) (x : Lanes.Term) (t : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range s.panel.nodes, Nodes.prob (s.panel.nodes-1) t i * (readCell x i j:ℝ)

def averaged (s : Slab) (tf : TriangleFree G) (w : V → ℝ) (x : Lanes.Term) :=
  ∑ j ∈ Finset.range book8.size, (plain tf).P w j * nodeValue s x (time s (density G w)) j

theorem read_value (tf : TriangleFree G) (w : V → ℝ) (x : Lanes.Term)
    (hs : s.panel.hosts = 410) :
    valueAt s tf w x = (x.num / (x.den:ℝ)) * averaged s tf w x := by
  unfold valueAt total
  conv_lhs => rw [Finset.sum_comm]
  rw [averaged,Finset.mul_sum]
  have hbook : s.panel.hosts = book8.size := hs
  rw [hbook]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < 410 := Finset.mem_range.mp hj
  rw [nodeValue,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [contribution,Term.charge,read_at x s hs (Finset.mem_range.mp hi) hj',
    weights,mix,time,Int.cast_mul,Int.cast_natCast]
  ring

theorem from_read (tf : TriangleFree G) (w : V → ℝ) (hs : s.panel.hosts = 410)
    (h : 0 ≤ averaged s tf w x) : 0 ≤ valueAt s tf w x := by
  rw [read_value tf w x hs]
  exact mul_nonneg (by positivity) h

theorem coordinate {r : ℝ} (hl : s.support.lo < s.support.hi) (hr : Holds s.support r) :
    0 ≤ time s r ∧ time s r ≤ 1 ∧
    r = (1-time s r)*s.support.lo + time s r*s.support.hi := by
  have h : 0 < (s.support.hi:ℝ)-s.support.lo := sub_pos.mpr (by exact_mod_cast hl)
  unfold time
  refine ⟨div_nonneg (sub_nonneg.mpr hr.1) h.le,(div_le_one h).mpr (by linarith only [hr.2]),?_⟩
  have hh := div_mul_cancel₀ (r-(s.support.lo:ℝ)) h.ne'
  linarith only [hh]

theorem two_nodes (hn : s.panel.nodes = 2) (x : Lanes.Term) (t : ℝ) (j : ℕ) :
    nodeValue s x t j = (1-t)*readCell x 0 j + t*readCell x 1 j := by
  simp only [nodeValue,hn,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nodes.prob]
  norm_num [Nat.choose]

theorem three_nodes (hn : s.panel.nodes = 3) (x : Lanes.Term) (t : ℝ) (j : ℕ) :
    nodeValue s x t j = (1-t)^2*readCell x 0 j + 2*t*(1-t)*readCell x 1 j +
       t^2*readCell x 2 j := by
  simp only [nodeValue,hn,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nodes.prob]
  norm_num [Nat.choose]
  ring_nf
  simp

end
end L128.Bound23.Price
#print axioms L128.Bound23.Price.read_at
#print axioms L128.Bound23.Price.read_value
#print axioms L128.Bound23.Price.three_nodes
