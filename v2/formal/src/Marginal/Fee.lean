import Price.Check

namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Universal Universal.Terminal Lanes Cover
set_option maxHeartbeats 1300000
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {s : Slab} {x : Lanes.Term}

def bill (tf : TriangleFree G) (w : V → ℝ) (x : Lanes.Term) (i : ℕ) :=
  ∑ j ∈ Finset.range book8.size, (plain tf).P w j * readCell x i j

theorem single_nodes (tf : TriangleFree G) (w : V → ℝ) (ha : s.panel.hosts = 410)
    (hb : s.support.lo < s.support.hi) (hr : Holds s.support (density G w))
    (h : ∀ i < s.panel.nodes, 0 ≤ bill tf w x i) :
    0 ≤ valueAt s tf w x := by
  obtain ⟨hl,hu,_⟩ := coordinate hb hr
  apply from_read tf w ha
  unfold averaged nodeValue
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i hi
  refine (mul_nonneg (Nodes.nonneg hl hu (s.panel.nodes-1) i) (h i (Finset.mem_range.mp hi))).trans_eq ?_
  rw [bill,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem single_scaled (tf : TriangleFree G) (w : V → ℝ) {k : ℝ} {a : ℕ → ℝ} {i : ℕ}
    (hk : 0 < k) (hm : ∀ j < 410, a j = k*readCell x i j)
    (h : 0 ≤ ∑ j ∈ Finset.range book8.size, (plain tf).P w j * a j) :
    0 ≤ bill tf w x i := by
  apply nonneg_of_mul_nonneg_right _ hk
  refine h.trans_eq ?_
  rw [bill,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hm j (Finset.mem_range.mp hj),mul_left_comm]

end
end L128.Bound23.Price
#print axioms L128.Bound23.Price.single_nodes
#print axioms L128.Bound23.Price.single_scaled
