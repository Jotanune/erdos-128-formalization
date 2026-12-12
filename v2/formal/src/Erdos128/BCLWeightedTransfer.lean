import Erdos128.BCLTransfer
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

universe u

variable {V : Type u} [Fintype V]

def CloneVertices (k : V → ℕ) := (v : V) × Fin (k v)

def multiplicityMass (k : V → ℕ) : ℕ := ∑ v, k v

def multiplicityWeights (k : V → ℕ) : V → ℝ :=
  fun v => (k v : ℝ) / (multiplicityMass k : ℝ)

instance cloneVerticesFintype (k : V → ℕ) : Fintype (CloneVertices k) :=
  inferInstanceAs (Fintype ((v : V) × Fin (k v)))

theorem cloneVertices_card (k : V → ℕ) :
    Fintype.card (CloneVertices k) = multiplicityMass k := by
  simp [CloneVertices, multiplicityMass, Fintype.card_sigma]

theorem fold_uniform_clones (k : V → ℕ) (N : ℕ) :
    foldWeights (fun z : CloneVertices k => z.1) (fun _ => (1 : ℝ) / N) =
      fun v => (k v : ℝ) / N := by
  classical
  funext v
  simp only [foldWeights, CloneVertices, Fintype.sum_sigma]
  have hi (a : V) : (∑ i : Fin (k a), if a = v then (1 : ℝ) / N else 0) =
      if a = v then (k a : ℝ) / N else 0 := by
    by_cases ha : a = v
    · simp only [if_pos ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div]
    · simp only [if_neg ha, Finset.sum_const_zero]
  simp_rw [hi]
  simp

theorem multiplicityWeights_normalized (k : V → ℕ) (hk : 0 < multiplicityMass k) :
    Normalized (multiplicityWeights k) := by
  constructor
  · intro v
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · simp only [multiplicityWeights, ← Finset.sum_div, ← Nat.cast_sum]
    exact div_self (by exact_mod_cast (Nat.ne_of_gt hk))

theorem multiplicityMass_scale (k : V → ℕ) (m : ℕ) :
    multiplicityMass (fun v => m * k v) = m * multiplicityMass k := by
  simp [multiplicityMass, Finset.mul_sum]

theorem multiplicityWeights_scale (k : V → ℕ) {m : ℕ} (hm : 0 < m) :
    multiplicityWeights (fun v => m * k v) = multiplicityWeights k := by
  funext v
  simp only [multiplicityWeights, multiplicityMass_scale, Nat.cast_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast (Nat.ne_of_gt hm))

/-- All zero multiplicities are allowed except that their total mass is positive.
Scaling them makes the ordinary graph arbitrarily large without changing w. -/
theorem clones_arbitrarily_large (k : V → ℕ) (hk : 0 < multiplicityMass k) (n0 : ℕ) :
    ∃ l : V → ℕ, multiplicityWeights l = multiplicityWeights k ∧
      n0 ≤ Fintype.card (CloneVertices l) ∧ 1 < Fintype.card (CloneVertices l) := by
  refine ⟨fun v => (n0 + 2) * k v, multiplicityWeights_scale k (by omega), ?_, ?_⟩
  all_goals rw [cloneVertices_card, multiplicityMass_scale]
  · nlinarith
  · nlinarith

def vertexCutCost (G : SimpleGraph V) (w : V → ℝ) (S : Set V) : ℝ :=
  energy G (restricted w S) + energy G (restricted w Sᶜ)

/-- Unit capacities count each unoriented original edge once, by
`energy_eq_upperEnergy`; no cardinality normalization is hidden here. -/
theorem uniform_energy_scale (G : SimpleGraph V) (N : ℕ) :
    energy G (fun _ => (1 : ℝ) / N) = energy G (fun _ => (1 : ℝ)) / (N : ℝ) ^ 2 := by
  have h := energy_scale G (fun _ : V => (1 : ℝ)) ((1 : ℝ) / N)
  calc
    _ = ((1 : ℝ) / N) ^ 2 * energy G (fun _ => (1 : ℝ)) := by
      simpa only [mul_one] using h
    _ = _ := by rw [div_pow]; ring

theorem clones_energy_exact (G : SimpleGraph V) (k : V → ℕ) :
    energy G (multiplicityWeights k) =
      energy (twinGraph G (fun z : CloneVertices k => z.1)) (fun _ => (1 : ℝ)) /
        (multiplicityMass k : ℝ) ^ 2 := by
  change energy G (fun v => (k v : ℝ) / (multiplicityMass k : ℝ)) = _
  rw [← fold_uniform_clones k (multiplicityMass k)]
  rw [energy_foldWeights, uniform_energy_scale]

theorem rational_cast_dense : DenseRange ((↑) : ℚ → ℝ) :=
  dense_of_exists_between fun _ _ h => Set.exists_range_iff.2 (exists_rat_btwn h)

theorem energy_continuous (G : SimpleGraph V) :
    Continuous (fun w : V → ℝ => energy G w) := by
  classical
  unfold energy
  apply Continuous.div_const
  apply continuous_finset_sum
  intro u _
  apply continuous_finset_sum
  intro v _
  by_cases h : G.Adj u v
  · simp only [if_pos h]
    exact (continuous_apply u).mul (continuous_apply v)
  · simp only [if_neg h]
    exact continuous_const

omit [Fintype V] in
theorem restricted_continuous (S : Set V) :
    Continuous (fun w : V → ℝ => restricted w S) := by
  classical
  apply continuous_pi
  intro v
  by_cases h : v ∈ S
  · simpa only [restricted, if_pos h] using (continuous_apply v : Continuous (fun w : V → ℝ => w v))
  · simp only [restricted, if_neg h]
    exact continuous_const

theorem vertexCutCost_continuous (G : SimpleGraph V) (S : Set V) :
    Continuous (fun w : V → ℝ => vertexCutCost G w S) :=
  ((energy_continuous G).comp (restricted_continuous S)).add
    ((energy_continuous G).comp (restricted_continuous Sᶜ))

theorem totalMass_continuous : Continuous (fun w : V → ℝ => ∑ v, w v) :=
  continuous_finset_sum _ (fun v _ => continuous_apply v)

/-- The minimum need not be defined: existence of a bounded cut is a finite
union of closed conditions, hence passes to limits without selecting cuts. -/
theorem cutBound_isClosed (G : SimpleGraph V) (c : ℝ) :
    IsClosed {w : V → ℝ | ∃ S : Set V,
      vertexCutCost G w S ≤ c * (∑ v, w v) ^ 2} := by
  classical
  have h (S : Set V) : IsClosed {w : V → ℝ |
      vertexCutCost G w S ≤ c * (∑ v, w v) ^ 2} :=
    isClosed_le (vertexCutCost_continuous G S)
      (continuous_const.mul (totalMass_continuous.pow 2))
  simpa only [Set.setOf_exists] using isClosed_iUnion_of_finite h

/-- Exact nonnegative rational-to-real extension. The homogeneous formulation
avoids assuming rational points are dense in the normalized simplex. -/
theorem rational_to_real_cut_bound (G : SimpleGraph V) (c : ℝ)
    (hRat : ∀ q : V → ℚ, (∀ v, 0 ≤ q v) → ∃ S : Set V,
      vertexCutCost G (fun v => (q v : ℝ)) S ≤ c * (∑ v, (q v : ℝ)) ^ 2)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ S : Set V, vertexCutCost G w S ≤ c * (∑ v, w v) ^ 2 := by
  let clip : (V → ℝ) → (V → ℝ) := fun a v => |a v|
  have hclip : Continuous clip :=
    continuous_pi (fun v => (continuous_apply v).abs)
  have hc : IsClosed {a : V → ℝ | ∃ S : Set V,
      vertexCutCost G (clip a) S ≤ c * (∑ v, clip a v) ^ 2} :=
    (cutBound_isClosed G c).preimage hclip
  have hd : DenseRange (fun q : V → ℚ => fun v => (q v : ℝ)) :=
    DenseRange.piMap (fun _ => rational_cast_dense)
  have hq (q : V → ℚ) : ∃ S : Set V,
      vertexCutCost G (clip (fun v => (q v : ℝ))) S ≤
        c * (∑ v, clip (fun u => (q u : ℝ)) v) ^ 2 := by
    obtain ⟨S, hS⟩ := hRat (fun v => |q v|) (fun v => abs_nonneg _)
    exact ⟨S, by simpa only [clip, Rat.cast_abs] using hS⟩
  have h : ∃ S : Set V, vertexCutCost G (clip w) S ≤ c * (∑ v, clip w v) ^ 2 :=
    hd.induction_on w hc hq
  have hwc : clip w = w := funext (fun v => abs_of_nonneg (hw v))
  simpa only [hwc] using h

/-- The strict density hypothesis survives the limiting argument by putting
its closed complement into the accepted set. Equality at R is not asserted. -/
theorem rational_to_real_dense_cut_bound (G : SimpleGraph V) (R c : ℝ)
    (hRat : ∀ q : V → ℚ, (∀ v, 0 ≤ q v) →
      R * (∑ v, (q v : ℝ)) ^ 2 < 2 * energy G (fun v => (q v : ℝ)) →
      ∃ S : Set V, vertexCutCost G (fun v => (q v : ℝ)) S ≤
        c * (∑ v, (q v : ℝ)) ^ 2)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hwR : R * (∑ v, w v) ^ 2 < 2 * energy G w) :
    ∃ S : Set V, vertexCutCost G w S ≤ c * (∑ v, w v) ^ 2 := by
  let clip : (V → ℝ) → (V → ℝ) := fun a v => |a v|
  have hclip : Continuous clip :=
    continuous_pi (fun v => (continuous_apply v).abs)
  have hc0 : IsClosed {a : V → ℝ |
      2 * energy G a ≤ R * (∑ v, a v) ^ 2 ∨
        ∃ S : Set V, vertexCutCost G a S ≤ c * (∑ v, a v) ^ 2} := by
    exact (isClosed_le (continuous_const.mul (energy_continuous G))
      (continuous_const.mul (totalMass_continuous.pow 2))).union (cutBound_isClosed G c)
  have hc := hc0.preimage hclip
  have hd : DenseRange (fun q : V → ℚ => fun v => (q v : ℝ)) :=
    DenseRange.piMap (fun _ => rational_cast_dense)
  have hq (q : V → ℚ) :
      2 * energy G (clip (fun v => (q v : ℝ))) ≤
          R * (∑ v, clip (fun u => (q u : ℝ)) v) ^ 2 ∨
      ∃ S : Set V, vertexCutCost G (clip (fun v => (q v : ℝ))) S ≤
        c * (∑ v, clip (fun u => (q u : ℝ)) v) ^ 2 := by
    by_cases hR : R * (∑ v, clip (fun u => (q u : ℝ)) v) ^ 2 <
        2 * energy G (clip (fun v => (q v : ℝ)))
    · right
      obtain ⟨S, hS⟩ := hRat (fun v => |q v|) (fun v => abs_nonneg _)
        (by simpa only [clip, Rat.cast_abs] using hR)
      exact ⟨S, by simpa only [clip, Rat.cast_abs] using hS⟩
    · exact Or.inl (le_of_not_gt hR)
  have h : 2 * energy G (clip w) ≤ R * (∑ v, clip w v) ^ 2 ∨
      ∃ S : Set V, vertexCutCost G (clip w) S ≤ c * (∑ v, clip w v) ^ 2 :=
    hd.induction_on w hc hq
  have hwc : clip w = w := funext (fun v => abs_of_nonneg (hw v))
  change _ ∨ _ at h
  rw [hwc] at h
  exact h.resolve_left (not_le_of_gt hwR)

/-- A finite nonnegative rational vector has one positive natural denominator
and natural numerators, including coordinates that are exactly zero. -/
theorem rational_common_multiplicities (q : V → ℚ) (hq : ∀ v, 0 ≤ q v) :
    ∃ N : ℕ, 0 < N ∧ ∃ k : V → ℕ, ∀ v, q v = (k v : ℚ) / N := by
  classical
  let N : ℕ := ∏ v, (q v).den
  have hN : 0 < N := Finset.prod_pos (fun v _ => (q v).den_pos)
  have hd (v : V) : (q v).den ∣ N :=
    Finset.dvd_prod_of_mem (fun v => (q v).den) (Finset.mem_univ v)
  let m (v : V) : ℕ := Classical.choose (hd v)
  have hm (v : V) : N = (q v).den * m v := Classical.choose_spec (hd v)
  let k : V → ℕ := fun v => (q v).num.toNat * m v
  refine ⟨N, hN, k, ?_⟩
  intro v
  apply (eq_div_iff (by exact_mod_cast (Nat.ne_of_gt hN) : (N : ℚ) ≠ 0)).mpr
  have hn : ((q v).num.toNat : ℚ) = ((q v).num : ℚ) := by
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq v)))
  have hden : ((q v).den : ℚ) ≠ 0 := by exact_mod_cast (q v).den_nz
  have hnum : q v * ((q v).den : ℚ) = ((q v).num : ℚ) := by
    conv_lhs => lhs; rw [← (q v).num_div_den]
    exact div_mul_cancel₀ _ hden
  calc
    q v * (N : ℚ) = q v * (((q v).den : ℚ) * (m v : ℚ)) := by rw [hm v, Nat.cast_mul]
    _ = (q v * ((q v).den : ℚ)) * (m v : ℚ) := by ring
    _ = ((q v).num.toNat : ℚ) * (m v : ℚ) := by rw [hnum, hn]
    _ = (k v : ℚ) := by simp [k]

theorem vertexCutCost_scale (G : SimpleGraph V) (w : V → ℝ) (S : Set V) (a : ℝ) :
    vertexCutCost G (fun v => a * w v) S = a ^ 2 * vertexCutCost G w S := by
  classical
  have hr (A : Set V) : restricted (fun v => a * w v) A =
      fun v => a * restricted w A v := by
    funext v
    by_cases hv : v ∈ A <;> simp [restricted, hv]
  simp only [vertexCutCost, hr, energy_scale]
  ring

theorem uniform_cut_scale (G : SimpleGraph V) (T : Set V) (N : ℕ) :
    vertexCutCost G (fun _ => (1 : ℝ) / N) T =
      vertexCutCost G (fun _ => (1 : ℝ)) T / (N : ℝ) ^ 2 := by
  have h := vertexCutCost_scale G (fun _ => (1 : ℝ)) T ((1 : ℝ) / N)
  calc
    _ = ((1 : ℝ) / N) ^ 2 * vertexCutCost G (fun _ => (1 : ℝ)) T := by
      simpa only [mul_one] using h
    _ = _ := by rw [div_pow]; ring

/-- Exact ordinary-graph input, stated as existence of a cut and left as an
explicit hypothesis. This definition is not an axiom or a proof of BCL. -/
def LargeOrderCutBound (c : ℝ) (n0 : ℕ) : Prop :=
  ∀ (U : Type u) [Fintype U] (H : SimpleGraph U), TriangleFree H →
    n0 ≤ Fintype.card U → ∃ T : Set U,
      vertexCutCost H (fun _ => (1 : ℝ)) T ≤ c * (Fintype.card U : ℝ) ^ 2

theorem rational_cut_bound_of_large_order (c : ℝ) (n0 : ℕ)
    (hOrd : LargeOrderCutBound.{u} c n0) (G : SimpleGraph V) (hTF : TriangleFree G)
    (q : V → ℚ) (hq : ∀ v, 0 ≤ q v) :
    ∃ S : Set V, vertexCutCost G (fun v => (q v : ℝ)) S ≤
      c * (∑ v, (q v : ℝ)) ^ 2 := by
  classical
  obtain ⟨N, hN, k, hk⟩ := rational_common_multiplicities q hq
  by_cases hzero : multiplicityMass k = 0
  · have hkv (v : V) : k v = 0 := by
      have hle : k v ≤ multiplicityMass k := Finset.single_le_sum
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega
    have hqz : (fun v => (q v : ℝ)) = 0 := by
      funext v
      rw [hk v, hkv v]
      simp
    refine ⟨∅, ?_⟩
    rw [hqz]
    simp [vertexCutCost, restricted, energy]
  · have hK : 0 < multiplicityMass k := Nat.pos_of_ne_zero hzero
    let m : ℕ := n0 + 2
    let l : V → ℕ := fun v => m * k v
    let D : ℕ := m * N
    let U := CloneVertices l
    let H : SimpleGraph U := twinGraph G (fun z => z.1)
    have hm : 0 < m := by dsimp [m]; omega
    have hsize : n0 ≤ Fintype.card U := by
      change n0 ≤ Fintype.card (CloneVertices l)
      rw [cloneVertices_card]
      dsimp [l]
      rw [multiplicityMass_scale]
      dsimp [m]
      nlinarith
    obtain ⟨T, hT⟩ := hOrd U H (twinGraph_triangleFree G _ hTF) hsize
    have hfold : foldWeights (fun z : U => z.1) (fun _ => (1 : ℝ) / D) =
        fun v => (q v : ℝ) := by
      change foldWeights (fun z : CloneVertices l => z.1) (fun _ => (1 : ℝ) / D) = _
      rw [fold_uniform_clones]
      funext v
      have hcast : (q v : ℝ) = (k v : ℝ) / N := by
        simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun a : ℚ => (a : ℝ)) (hk v)
      rw [hcast]
      dsimp [l, D]
      simp only [Nat.cast_mul]
      exact mul_div_mul_left _ _ (by exact_mod_cast (Nat.ne_of_gt hm))
    obtain ⟨S, hS⟩ := twin_cut_rounds_to_original G (fun z : U => z.1)
      (fun _ => (1 : ℝ) / D) (fun _ => by positivity) T
    rw [hfold] at hS
    change vertexCutCost G (fun v => (q v : ℝ)) S ≤
      vertexCutCost H (fun _ => (1 : ℝ) / D) T at hS
    have hmass : (∑ v, (q v : ℝ)) = (Fintype.card U : ℝ) / D := by
      have h := foldWeights_sum (fun z : U => z.1) (fun _ => (1 : ℝ) / D)
        (fun _ : V => (1 : ℝ))
      rw [hfold] at h
      simpa only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one_div] using h
    refine ⟨S, hS.trans ?_⟩
    rw [uniform_cut_scale, hmass]
    calc
      vertexCutCost H (fun _ => (1 : ℝ)) T / (D : ℝ) ^ 2 ≤
          (c * (Fintype.card U : ℝ) ^ 2) / (D : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hT (sq_nonneg _)
      _ = c * ((Fintype.card U : ℝ) / D) ^ 2 := by rw [div_pow]; ring

/-- Complete transfer of the large-order ordinary input to real nonnegative
weights. The ordinary theorem remains a visible, unproved input. -/
theorem real_cut_bound_of_large_order (c : ℝ) (n0 : ℕ)
    (hOrd : LargeOrderCutBound.{u} c n0) (G : SimpleGraph V) (hTF : TriangleFree G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ S : Set V, vertexCutCost G w S ≤ c * (∑ v, w v) ^ 2 :=
  rational_to_real_cut_bound G c
    (fun q hq => rational_cut_bound_of_large_order c n0 hOrd G hTF q hq) w hw

theorem normalized_cut_bound_of_large_order (c : ℝ) (n0 : ℕ)
    (hOrd : LargeOrderCutBound.{u} c n0) (G : SimpleGraph V) (hTF : TriangleFree G)
    (w : V → ℝ) (hw : Normalized w) :
    ∃ S : Set V, vertexCutCost G w S ≤ c := by
  simpa only [hw.2, one_pow, mul_one] using
    real_cut_bound_of_large_order c n0 hOrd G hTF w hw.1

/-- The binomial density input uses n(n-1)/2, not n^2/2. -/
def LargeOrderDenseCutBound (R c : ℝ) (n0 : ℕ) : Prop :=
  ∀ (U : Type u) [Fintype U] (H : SimpleGraph U), TriangleFree H →
    n0 ≤ Fintype.card U →
    R * (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / 2 ≤
      energy H (fun _ => (1 : ℝ)) →
    ∃ T : Set U, vertexCutCost H (fun _ => (1 : ℝ)) T ≤
      c * (Fintype.card U : ℝ) ^ 2

theorem rational_dense_cut_bound_of_large_order (R c : ℝ) (hR0 : 0 ≤ R) (n0 : ℕ)
    (hOrd : LargeOrderDenseCutBound.{u} R c n0) (G : SimpleGraph V) (hTF : TriangleFree G)
    (q : V → ℚ) (hq : ∀ v, 0 ≤ q v)
    (hqR : R * (∑ v, (q v : ℝ)) ^ 2 < 2 * energy G (fun v => (q v : ℝ))) :
    ∃ S : Set V, vertexCutCost G (fun v => (q v : ℝ)) S ≤
      c * (∑ v, (q v : ℝ)) ^ 2 := by
  classical
  obtain ⟨N, hN, k, hk⟩ := rational_common_multiplicities q hq
  have hK : 0 < multiplicityMass k := by
    by_contra h
    have hzero : multiplicityMass k = 0 := by omega
    have hkv (v : V) : k v = 0 := by
      have hle : k v ≤ multiplicityMass k := Finset.single_le_sum
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega
    have hqz : (fun v => (q v : ℝ)) = 0 := by
      funext v
      rw [hk v, hkv v]
      simp
    rw [hqz] at hqR
    simp [energy] at hqR
  let m : ℕ := n0 + 2
  let l : V → ℕ := fun v => m * k v
  let D : ℕ := m * N
  let U := CloneVertices l
  let H : SimpleGraph U := twinGraph G (fun z => z.1)
  have hm : 0 < m := by dsimp [m]; omega
  have hD : 0 < D := Nat.mul_pos hm hN
  have hD2 : 0 < (D : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hD)
  have hsize : n0 ≤ Fintype.card U := by
    change n0 ≤ Fintype.card (CloneVertices l)
    rw [cloneVertices_card]
    dsimp [l]
    rw [multiplicityMass_scale]
    dsimp [m]
    nlinarith
  have hfold : foldWeights (fun z : U => z.1) (fun _ => (1 : ℝ) / D) =
      fun v => (q v : ℝ) := by
    change foldWeights (fun z : CloneVertices l => z.1) (fun _ => (1 : ℝ) / D) = _
    rw [fold_uniform_clones]
    funext v
    have hcast : (q v : ℝ) = (k v : ℝ) / N := by
      simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun a : ℚ => (a : ℝ)) (hk v)
    rw [hcast]
    dsimp [l, D]
    simp only [Nat.cast_mul]
    exact mul_div_mul_left _ _ (by exact_mod_cast (Nat.ne_of_gt hm))
  have hmass : (∑ v, (q v : ℝ)) = (Fintype.card U : ℝ) / D := by
    have h := foldWeights_sum (fun z : U => z.1) (fun _ => (1 : ℝ) / D)
      (fun _ : V => (1 : ℝ))
    rw [hfold] at h
    simpa only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div] using h
  have henergy : energy G (fun v => (q v : ℝ)) = energy H (fun _ => (1 : ℝ)) / (D : ℝ) ^ 2 := by
    rw [← hfold, energy_foldWeights, uniform_energy_scale]
  have hnum : R * (Fintype.card U : ℝ) ^ 2 < 2 * energy H (fun _ => (1 : ℝ)) := by
    rw [hmass, henergy, div_pow] at hqR
    have hr : (R * (Fintype.card U : ℝ) ^ 2) / (D : ℝ) ^ 2 <
        (2 * energy H (fun _ => (1 : ℝ))) / (D : ℝ) ^ 2 := by
      simpa only [mul_div_assoc] using hqR
    exact (div_lt_div_iff_of_pos_right hD2).mp hr
  have hdensity : R * (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / 2 ≤
      energy H (fun _ => (1 : ℝ)) := by
    have hp := mul_nonneg hR0 (Nat.cast_nonneg (Fintype.card U) : (0 : ℝ) ≤ _)
    nlinarith only [hnum, hp]
  obtain ⟨T, hT⟩ := hOrd U H (twinGraph_triangleFree G _ hTF) hsize hdensity
  obtain ⟨S, hS⟩ := twin_cut_rounds_to_original G (fun z : U => z.1)
    (fun _ => (1 : ℝ) / D) (fun _ => by positivity) T
  rw [hfold] at hS
  change vertexCutCost G (fun v => (q v : ℝ)) S ≤
    vertexCutCost H (fun _ => (1 : ℝ) / D) T at hS
  refine ⟨S, hS.trans ?_⟩
  rw [uniform_cut_scale, hmass]
  calc
    vertexCutCost H (fun _ => (1 : ℝ)) T / (D : ℝ) ^ 2 ≤
        (c * (Fintype.card U : ℝ) ^ 2) / (D : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hT (sq_nonneg _)
    _ = c * ((Fintype.card U : ℝ) / D) ^ 2 := by rw [div_pow]; ring

theorem real_dense_cut_bound_of_large_order (R c : ℝ) (hR0 : 0 ≤ R) (n0 : ℕ)
    (hOrd : LargeOrderDenseCutBound.{u} R c n0) (G : SimpleGraph V) (hTF : TriangleFree G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hwR : R * (∑ v, w v) ^ 2 < 2 * energy G w) :
    ∃ S : Set V, vertexCutCost G w S ≤ c * (∑ v, w v) ^ 2 :=
  rational_to_real_dense_cut_bound G R c
    (fun q hq hqR => rational_dense_cut_bound_of_large_order R c hR0 n0 hOrd G hTF q hq hqR)
    w hw hwR

theorem normalized_dense_cut_bound_of_large_order (R c : ℝ) (hR0 : 0 ≤ R) (n0 : ℕ)
    (hOrd : LargeOrderDenseCutBound.{u} R c n0) (G : SimpleGraph V) (hTF : TriangleFree G)
    (w : V → ℝ) (hw : Normalized w) (hwR : R < 2 * energy G w) :
    ∃ S : Set V, vertexCutCost G w S ≤ c := by
  have hR : R * (∑ v, w v) ^ 2 < 2 * energy G w := by
    simpa only [hw.2, one_pow, mul_one] using hwR
  simpa only [hw.2, one_pow, mul_one] using
    real_dense_cut_bound_of_large_order R c hR0 n0 hOrd G hTF w hw.1 hR

#print axioms rational_to_real_cut_bound
#print axioms rational_to_real_dense_cut_bound
#print axioms rational_common_multiplicities
#print axioms normalized_cut_bound_of_large_order
#print axioms normalized_dense_cut_bound_of_large_order

end Erdos128
