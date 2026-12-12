import Bound23.Sums
import Bound23.Core

namespace L128.Bound23.Lanes
open Erdos128 Host Universal Universal.Terminal Cover Ceiling
set_option maxHeartbeats 1000000

def cells (s : Slab) := s.panel.nodes * s.panel.hosts
def coord (s : Slab) (i j : ℕ) := i * s.panel.hosts + j

def comparison (s : Slab) (n count word : ℕ) : Bool :=
  decide (n = cells s ∧ count ≤ 16384 ∧ s.panel.scale = decimal) &&
  each s.panel.nodes (fun i => each s.panel.hosts (fun j =>
    decide ((digit word (coord s i j):ℤ) - count * (center:ℤ) = s.upper i j)))

structure Tallied (s : Slab) (xs : List Term) : Prop where
  perTerm : ∀ i < s.panel.nodes, ∀ j < s.panel.hosts, ∀ x ∈ xs,
    rounded s.panel.scale x.den (x.charged (cells s) (coord s i j)) (x.ceiling (cells s) (coord s i j)) = true
  total : ∀ i < s.panel.nodes, ∀ j < s.panel.hosts,
    roundedTotal (cells s) (coord s i j) xs = s.upper i j

variable {s : Slab} {n i j count word : ℕ} {xs : List Term}

theorem coord_lt (hi : i < s.panel.nodes) (hj : j < s.panel.hosts) :
    coord s i j < cells s := by
  refine lt_of_lt_of_le (Nat.add_lt_add_left hj (i*s.panel.hosts)) ?_
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hi

theorem comparison_sound (ht : Verified n count word xs)
    (h : comparison s n count word = true) : Tallied s xs := by
  simp only [comparison, Bool.and_eq_true, decide_eq_true_eq, each_iff] at h
  obtain ⟨⟨rfl',hc,hd⟩,he⟩ := h
  subst n
  refine ⟨?_,?_⟩
  · intro i hi j hj t hm
    rw [hd]
    exact ht.row hm (coord_lt hi hj)
  · intro i hi j hj
    exact (ht.cell hc _ (coord_lt hi hj)).trans (he i hi j hj)

noncomputable section

def contribution (s : Slab) (x : Term) (i j : ℕ) : ℝ :=
  (x.charged (cells s) (coord s i j):ℝ) / x.den

theorem summand_bound (s : Slab) (i j : ℕ)
    (h : ∀ x ∈ xs, rounded s.panel.scale x.den (x.charged (cells s) (coord s i j))
      (x.ceiling (cells s) (coord s i j)) = true) :
    (s.panel.scale:ℝ)*(xs.map (fun x => contribution s x i j)).sum ≤
      (roundedTotal (cells s) (coord s i j) xs:ℝ) := by
  induction xs with
  | nil => simp [roundedTotal]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,mul_add]
    have hh := Ceiling.sound (h x List.mem_cons_self)
    have hl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [roundedTotal,List.map_cons,List.sum_cons,Int.cast_add]
    exact add_le_add hh.2 hl

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

def valueAt (s : Slab) (tf : TriangleFree G) (w : V → ℝ) (x : Term) : ℝ :=
  Ceiling.total s.panel (weights s tf w) (contribution s x)

theorem true_sum (s : Slab) (tf : TriangleFree G) (w : V → ℝ) (xs : List Term) :
    (xs.map (valueAt s tf w)).sum = Ceiling.total s.panel (weights s tf w)
      (fun i j => (xs.map (fun x => contribution s x i j)).sum) := by
  induction xs with
  | nil => simp [Ceiling.total]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [valueAt,Ceiling.total,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]

/-- Every separately rounded term is used. There is no premise that
    the sum of physical inequalities is already negative. -/
theorem numerical_separator (hs : s.test = true) (h : Tallied s xs)
    (tf : TriangleFree G) (hw : Normalized w) (hr : Holds s.active (density G w)) :
    (xs.map (valueAt s tf w)).sum < (s.a:ℝ) * density G w := by
  obtain ⟨hc,hh,hp,hd,_⟩ := Slab.geometry hs hr
  have hn : ∀ i < s.panel.nodes, ∀ j < s.panel.hosts, 0 ≤ weights s tf w i j :=
    (mixed_law hw (plain tf) hc hh hp hd).1
  apply lt_of_mul_lt_mul_right _ (Ceiling.scale_pos hc).le
  apply lt_of_le_of_lt _ (separate hs tf hw hr)
  rw [true_sum]
  unfold evaluation Ceiling.total
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rw [mul_assoc,mul_comm _ (s.panel.scale:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hn _ hi' _ hj')
  rw [← h.total i hi' j hj']
  exact summand_bound _ _ _ (h.perTerm i hi' j hj')

end
end L128.Bound23.Lanes
#print axioms L128.Bound23.Lanes.comparison_sound
#print axioms L128.Bound23.Lanes.numerical_separator
