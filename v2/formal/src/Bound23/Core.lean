import Universal.Terminal

/- Quantitative separation of an actual iid law by an upper array.
   The passage from each graph inequality to this array is a separate issue. -/
namespace L128.Bound23
open Erdos128 Host Host.Plain Universal Universal.Terminal Cover Ceiling

structure Slab where
  support : Band
  active : Band
  a : ℤ
  shift : ℤ
  panel : Panel

def Slab.test (s : Slab) : Bool :=
  Ceiling.check s.panel &&
  decide (s.panel.scale = 10^30 ∧ s.panel.hosts = book8.size ∧
    s.support.lo < s.support.hi ∧ s.support.lo ≤ s.active.lo ∧
    s.active.lo ≤ s.active.hi ∧ s.active.hi ≤ s.support.hi ∧
    (s.shift:ℚ) ≤ s.a * s.active.lo * s.panel.scale ∧
    (s.shift:ℚ) ≤ s.a * s.active.hi * s.panel.scale)

def Slab.upper (s : Slab) (i j : Nat) : ℤ := numerator s.panel i j + s.shift

noncomputable section
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {s : Slab}

def weights (s : Slab) (tf : TriangleFree G) (w : V → ℝ) :=
  mix s.panel s.support (density G w) ((plain tf).P w)

def evaluation (s : Slab) (tf : TriangleFree G) (w : V → ℝ) : ℝ :=
  total s.panel (weights s tf w) (fun i j => (s.upper i j:ℝ))

theorem Slab.geometry (hs : s.test = true) {r : ℝ} (hr : Holds s.active r) :
    Ceiling.check s.panel = true ∧ s.panel.hosts = book8.size ∧
    s.support.lo < s.support.hi ∧ Holds s.support r ∧
    (s.shift:ℝ) ≤ s.a * r * s.panel.scale := by
  simp only [Slab.test, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨hc,_,he,hp,hl,_,hu,hL,hU⟩ := hs
  refine ⟨hc,he,hp,⟨le_trans (by exact_mod_cast hl) hr.1,
    le_trans hr.2 (by exact_mod_cast hu)⟩,?_⟩
  rcases le_total 0 (s.a:ℝ) with ha|ha
  · have hh : (s.shift:ℝ) ≤ s.a * (s.active.lo:ℝ) * s.panel.scale := by exact_mod_cast hL
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr.1 ha) (Nat.cast_nonneg _))
  · have hh : (s.shift:ℝ) ≤ s.a * (s.active.hi:ℝ) * s.panel.scale := by exact_mod_cast hU
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left hr.2 ha) (Nat.cast_nonneg _))

/-- The ceiling is evaluated against the actual distribution of eight independent
    draws with replacement. This is a strict upper bound, not a row-validity lemma. -/
theorem separate (hs : s.test = true) (tf : TriangleFree G) (hw : Normalized w)
    (hr : Holds s.active (density G w)) :
    evaluation s tf w < (s.a:ℝ) * density G w * s.panel.scale := by
  obtain ⟨hc,hh,hp,hd,hq⟩ := Slab.geometry hs hr
  have H := mixed_law hw (plain tf) hc hh hp hd
  let μ := weights s tf w
  have hn : ∀ i < s.panel.nodes, ∀ j < s.panel.hosts, 0 ≤ μ i j := H.1
  have hm : Ceiling.mass s.panel μ = 1 := H.2
  have he : evaluation s tf w ≤ Ceiling.mass s.panel μ * ((s.shift:ℝ)-1) := by
    change (∑ i ∈ Finset.range s.panel.nodes, ∑ j ∈ Finset.range s.panel.hosts,
      μ i j * (s.upper i j:ℝ)) ≤ _
    unfold Ceiling.mass
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    apply mul_le_mul_of_nonneg_left _ (hn i hi' j hj')
    rw [Slab.upper, Int.cast_add]
    linarith only [Ceiling.negative hc hi' hj']
  rw [hm,one_mul] at he
  exact lt_of_le_of_lt he (lt_of_lt_of_le (sub_lt_self _ zero_lt_one) hq)

/-- Given the summands of a certificate and the entrywise rounding proof, the
    strict separator also applies to their sum, with no restriction on their signs. -/
theorem separate_sum {ι : Type*} (T : Finset ι) (D : ι → ℕ) (A U : ι → ℕ → ℕ → ℤ)
    (hs : s.test = true) (tf : TriangleFree G) (hw : Normalized w)
    (hr : Holds s.active (density G w))
    (rounds : ∀ i < s.panel.nodes, ∀ j < s.panel.hosts, ∀ k ∈ T,
      rounded s.panel.scale (D k) (A k i j) (U k i j) = true)
    (upper : ∀ i < s.panel.nodes, ∀ j < s.panel.hosts, ∑ k ∈ T, U k i j ≤ s.upper i j) :
    (∑ k ∈ T, total s.panel (weights s tf w) (fun i j => (A k i j:ℝ) / D k)) <
      (s.a:ℝ) * density G w := by
  obtain ⟨hc,hh,hp,hd,_⟩ := Slab.geometry hs hr
  have hn : ∀ i < s.panel.nodes, ∀ j < s.panel.hosts, 0 ≤ weights s tf w i j :=
    (mixed_law hw (plain tf) hc hh hp hd).1
  apply lt_of_mul_lt_mul_right _ (Ceiling.scale_pos hc).le
  apply lt_of_le_of_lt _ (separate hs tf hw hr)
  unfold evaluation total
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rw [← Finset.mul_sum,mul_assoc,mul_comm _ (s.panel.scale:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hn _ hi' _ hj')
  exact Ceiling.recombine T D (fun k => A k i j) (fun k => U k i j)
    (rounds i hi' j hj') (upper i hi' j hj')

end
end L128.Bound23
#print axioms L128.Bound23.separate
#print axioms L128.Bound23.separate_sum
