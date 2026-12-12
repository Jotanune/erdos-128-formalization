import Erdos128.WeightedMantel
import Erdos128.PhysicalDuality
import Erdos128.UniformPurity
import Mathlib.Data.Fintype.Powerset

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

def completionPsi (a : ℝ) : ℝ :=
  if a ≤ 3 / 8 then 3 * a ^ 2 / 2 - 5 * a / 4 + 9 / 32
  else if a ≤ 1 / 2 then a * (1 / 2 - a) / 2 else 0

theorem completionPsi_basic_lower (a : ℝ) (ha : a ≤ 1 / 2) :
    a * (1 / 2 - a) / 2 ≤ completionPsi a := by
  by_cases hb : a ≤ 3 / 8
  · simp only [completionPsi, if_pos hb]
    nlinarith [sq_nonneg (a - 3 / 8)]
  · simpa only [completionPsi, if_neg hb, if_pos ha] using le_refl (a * (1 / 2 - a) / 2)

theorem completionPsi_half : completionPsi (1 / 2) = 0 := by norm_num [completionPsi]

theorem completionPsi_antitone (a b : ℝ) (_ha : (1 : ℝ) / 3 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 / 2) : completionPsi b ≤ completionPsi a := by
  have hah : a ≤ 1 / 2 := le_trans hab hb
  by_cases hac : a ≤ 3 / 8
  · by_cases hbc : b ≤ 3 / 8
    · simp only [completionPsi, if_pos hac, if_pos hbc]
      have hp := mul_nonneg (sub_nonneg.mpr hab)
        (show 0 ≤ 5 / 4 - 3 * (a + b) / 2 by linarith)
      nlinarith only [hp]
    · simp only [completionPsi, if_pos hac, if_neg hbc, if_pos hb]
      have hp1 := mul_nonneg (show 0 ≤ 3 / 8 - a by linarith)
        (show 0 ≤ 5 / 4 - 3 * (a + 3 / 8) / 2 by linarith)
      have hp2 := mul_nonneg (show 0 ≤ b - 3 / 8 by linarith)
        (show 0 ≤ (b + 3 / 8) / 2 - 1 / 4 by linarith)
      nlinarith only [hp1, hp2]
  · have hbc : ¬ b ≤ (3 : ℝ) / 8 := by linarith
    simp only [completionPsi, if_neg hac, if_neg hbc, if_pos hah, if_pos hb]
    have hp := mul_nonneg (sub_nonneg.mpr hab)
      (show 0 ≤ (a + b) / 2 - 1 / 4 by linarith)
    nlinarith only [hp]

/-- A physical proportional half on any set of mass at least one half. -/
theorem proportional_set_half (G : SimpleGraph V) {w : V → ℝ} (hw : Normalized w)
    (S : Set V) (hm : (1 : ℝ) / 2 ≤ setMass w S) :
    ∃ f, PhysicalHalf w f ∧ energy G f = energy G (restricted w S) / (4 * (setMass w S) ^ 2) := by
  let z := 2 * setMass w S - 1
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hS : (∑ v, restricted w S v) = (1 + z) / 2 := by
    change setMass w S = (1 + z) / 2
    dsimp [z]
    ring
  refine ⟨cutHalf1 w S z, cutHalf1_feasible hw S z hz hS, ?_⟩
  unfold cutHalf1
  rw [energy_scale]
  dsimp [z]
  rw [show 1 + (2 * setMass w S - 1) = 2 * setMass w S by ring]
  rw [div_pow, one_pow, show (2 * setMass w S) ^ 2 = 4 * (setMass w S) ^ 2 by ring]
  ring

/-- This proves the whole large-independent-set branch, including mass 1/2. -/
theorem independent_set_half_zero (G : SimpleGraph V) {w : V → ℝ} (hw : Normalized w)
    (S : Set V) (hS : IndependentSet G S) (hm : (1 : ℝ) / 2 ≤ setMass w S) :
    ∃ f, PhysicalHalf w f ∧ energy G f = 0 := by
  obtain ⟨f, hf, he⟩ := proportional_set_half G hw S hm
  refine ⟨f, hf, ?_⟩
  rw [energy_restricted_independent G w S hS] at he
  simpa using he

theorem independent_mass_lt_half_of_obstruction (G : SimpleGraph V) {w : V → ℝ}
    (hw : Normalized w) (T : ℝ) (hT : 0 < T) (hNo : NoCheapHalf G w T)
    (S : Set V) (hS : IndependentSet G S) : setMass w S < (1 : ℝ) / 2 := by
  by_contra hn
  obtain ⟨f, hf, he⟩ := independent_set_half_zero G hw S hS (le_of_not_gt hn)
  have h := hNo f hf
  rw [he] at h
  linarith

theorem maximum_independent_set_exists (G : SimpleGraph V) (w : V → ℝ) :
    ∃ A : Set V, IndependentSet G A ∧
      ∀ S : Set V, IndependentSet G S → setMass w S ≤ setMass w A := by
  have he : IndependentSet G (∅ : Set V) := by
    intro u v hu
    simp at hu
  let s := (Finset.univ : Finset (Set V)).filter (fun S => IndependentSet G S)
  have hne : s.Nonempty := ⟨∅, by simp [s, he]⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image s (fun S => setMass w S) hne
  refine ⟨A, (Finset.mem_filter.mp hA).2, ?_⟩
  intro S hS
  exact hmax S (by simp [s, hS])

def singleMass (v : V) (a : ℝ) : V → ℝ := fun u => if u = v then a else 0

def addAt (f : V → ℝ) (v : V) (a : ℝ) : V → ℝ := fun u => f u + singleMass v a u

theorem sum_addAt (f : V → ℝ) (v : V) (a : ℝ) :
    (∑ u, addAt f v a u) = (∑ u, f u) + a := by
  simp [addAt, singleMass, Finset.sum_add_distrib]

theorem singleMass_energy (G : SimpleGraph V) (v : V) (a : ℝ) :
    energy G (singleMass v a) = 0 := by
  have hi : IndependentSet G ({v} : Set V) := by
    intro u z hu hz huz
    simp only [Set.mem_singleton_iff] at hu hz
    subst u
    subst z
    exact G.loopless v huz
  have hf : singleMass v a = restricted (fun _ : V => a) ({v} : Set V) := by
    funext u
    simp [singleMass, restricted]
  rw [hf]
  exact energy_restricted_independent G _ _ hi

theorem interaction_singleMass (G : SimpleGraph V) (f : V → ℝ) (v : V) (a : ℝ) :
    interaction G f (singleMass v a) = a * weightedDegree G f v := by
  rw [interaction_eq_degree_sum]
  simp [singleMass, ite_mul]

/-- Exact energy increment, valid without triangle-freeness or a sign on a. -/
theorem energy_addAt (G : SimpleGraph V) (f : V → ℝ) (v : V) (a : ℝ) :
    energy G (addAt f v a) = energy G f + a * weightedDegree G f v := by
  have h := energy_affine G f (singleMass v a) 1
  simpa only [one_mul, one_pow, singleMass_energy, interaction_singleMass, mul_zero, add_zero,
    addAt] using h

omit [Fintype V] in
theorem addAt_ge (f : V → ℝ) (v : V) (a : ℝ) (ha : 0 ≤ a) : ∀ u, f u ≤ addAt f v a u := by
  intro u
  by_cases hu : u = v <;> simp [addAt, singleMass, hu, ha]

theorem degree_monotone_vector (G : SimpleGraph V) {f g : V → ℝ} (hfg : ∀ u, f u ≤ g u)
    (v : V) : weightedDegree G f v ≤ weightedDegree G g v := by
  apply Finset.sum_le_sum
  intro u _
  by_cases h : G.Adj v u <;> simp [h, hfg u]

structure CompletionPrefix (G : SimpleGraph V) (w f0 : V → ℝ) (k : ℝ) (f : V → ℝ) : Prop where
  lower : ∀ v, f0 v ≤ f v
  upper : ∀ v, f v ≤ w v
  mass : (∑ v, f v) ≤ (1 : ℝ) / 2
  cost : energy G f ≤ energy G f0 + k * ((∑ v, f v) - ∑ v, f0 v)

def BlockedOn (G : SimpleGraph V) (w : V → ℝ) (k : ℝ) (S : Finset V) (f : V → ℝ) : Prop :=
  ∀ v ∈ S, f v = w v ∨ k < weightedDegree G f v

theorem blockedOn_monotone (G : SimpleGraph V) (w : V → ℝ) (k : ℝ) (S : Finset V)
    {f g : V → ℝ} (hf : BlockedOn G w k S f) (hfg : ∀ v, f v ≤ g v)
    (hgw : ∀ v, g v ≤ w v) : BlockedOn G w k S g := by
  intro v hv
  rcases hf v hv with h | h
  · exact Or.inl (le_antisymm (hgw v) (by rw [← h]; exact hfg v))
  · exact Or.inr (lt_of_lt_of_le h (degree_monotone_vector G hfg v))

theorem prefix_addAt (G : SimpleGraph V) (w f0 : V → ℝ) (k : ℝ) {f : V → ℝ}
    (hf : CompletionPrefix G w f0 k f) (v : V) (a : ℝ) (ha : 0 ≤ a)
    (hac : a ≤ w v - f v) (ham : a ≤ (1 : ℝ) / 2 - ∑ u, f u)
    (hd : weightedDegree G f v ≤ k) : CompletionPrefix G w f0 k (addAt f v a) := by
  constructor
  · intro u
    exact le_trans (hf.lower u) (addAt_ge f v a ha u)
  · intro u
    by_cases hu : u = v
    · subst u
      simp only [addAt, singleMass, if_true]
      linarith
    · simpa [addAt, singleMass, hu] using hf.upper u
  · rw [sum_addAt]
    linarith
  · rw [energy_addAt, sum_addAt]
    have h := mul_le_mul_of_nonneg_left hd ha
    nlinarith [hf.cost]

/-- A finite scan of coordinates suffices; no twin-splitting premise is used. -/
theorem greedy_prefix_finset (G : SimpleGraph V) (w f0 : V → ℝ) (k : ℝ)
    (hfw : ∀ v, f0 v ≤ w v) (hfm : (∑ v, f0 v) ≤ (1 : ℝ) / 2) (S : Finset V) :
    ∃ f, CompletionPrefix G w f0 k f ∧
      ((∑ v, f v) = (1 : ℝ) / 2 ∨ BlockedOn G w k S f) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨f0, ⟨fun _ => le_rfl, hfw, hfm, ?_⟩, Or.inr ?_⟩
    · simp
    · intro v hv
      simp at hv
  | @insert v S hv ih =>
    obtain ⟨f, hf, hs⟩ := ih
    by_cases hh : (∑ u, f u) = (1 : ℝ) / 2
    · exact ⟨f, hf, Or.inl hh⟩
    have hold : BlockedOn G w k S f := hs.resolve_left hh
    by_cases hfv : f v = w v
    · refine ⟨f, hf, Or.inr ?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Or.inl hfv
      · exact hold u hu
    by_cases hd : k < weightedDegree G f v
    · refine ⟨f, hf, Or.inr ?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Or.inr hd
      · exact hold u hu
    let a := min (w v - f v) ((1 : ℝ) / 2 - ∑ u, f u)
    have ha : 0 ≤ a := le_min (sub_nonneg.mpr (hf.upper v)) (sub_nonneg.mpr hf.mass)
    have hac : a ≤ w v - f v := min_le_left _ _
    have ham : a ≤ (1 : ℝ) / 2 - ∑ u, f u := min_le_right _ _
    have hg := prefix_addAt G w f0 k hf v a ha hac ham (le_of_not_gt hd)
    have hfg := addAt_ge f v a ha
    by_cases horder : w v - f v ≤ (1 : ℝ) / 2 - ∑ u, f u
    · refine ⟨addAt f v a, hg, Or.inr ?_⟩
      have hb := blockedOn_monotone G w k S hold hfg hg.upper
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · left
        simp only [addAt, singleMass, if_pos rfl]
        dsimp [a]
        rw [min_eq_left horder]
        ring
      · exact hb u hu
    · refine ⟨addAt f v a, hg, Or.inl ?_⟩
      rw [sum_addAt]
      dsimp [a]
      rw [min_eq_right (le_of_lt (lt_of_not_ge horder))]
      ring

/-- The exact first phase of independent-set completion on the original capacities. -/
theorem independent_completion_greedy_prefix (G : SimpleGraph V) {w : V → ℝ}
    (hw : Normalized w) (A : Set V) (hA : IndependentSet G A)
    (ha : setMass w A ≤ (1 : ℝ) / 2) :
    ∃ f, (∀ v, 0 ≤ f v ∧ f v ≤ w v) ∧ setMass w A ≤ (∑ v, f v) ∧
      (∑ v, f v) ≤ (1 : ℝ) / 2 ∧
      energy G f ≤ (1 / 2 - setMass w A) * ((∑ v, f v) - setMass w A) ∧
      ((∑ v, f v) = (1 : ℝ) / 2 ∨
        ∀ v, f v < w v → 1 / 2 - setMass w A < weightedDegree G f v) := by
  have hf0w : ∀ v, restricted w A v ≤ w v := by
    intro v
    by_cases hv : v ∈ A <;> simp [restricted, hv, hw.1 v]
  obtain ⟨f, hf, hs⟩ := greedy_prefix_finset G w (restricted w A) (1 / 2 - setMass w A)
    hf0w ha Finset.univ
  refine ⟨f, ?_, ?_, hf.mass, ?_, ?_⟩
  · intro v
    have hz : 0 ≤ restricted w A v := by
      by_cases hv : v ∈ A <;> simp [restricted, hv, hw.1 v]
    exact ⟨le_trans hz (hf.lower v), hf.upper v⟩
  · exact Finset.sum_le_sum fun v _ => hf.lower v
  · simpa only [energy_restricted_independent G w A hA, zero_add] using hf.cost
  · rcases hs with h | h
    · exact Or.inl h
    · right
      intro v hv
      rcases h v (Finset.mem_univ v) with he | he
      · exact False.elim ((ne_of_lt hv) he)
      · exact he

theorem greedy_full_half_cost (a b E : ℝ) (ha : (1 : ℝ) / 3 ≤ a) (hab : a ≤ 1 / 2)
    (hb : b = 1 / 2) (hE : E ≤ (1 / 2 - a) * (b - a)) : E ≤ completionPsi a := by
  have hk : 0 ≤ (1 : ℝ) / 2 - a := by linarith
  have h : (1 / 2 - a) ^ 2 ≤ a * (1 / 2 - a) / 2 := by
    have hp := mul_nonneg hk (show 0 ≤ 3 * a / 2 - 1 / 2 by linarith)
    nlinarith only [hp]
  have hp := completionPsi_basic_lower a hab
  subst b
  nlinarith only [hE, h, hp]

theorem completion_mass_partition (w : V → ℝ) (S : Set V) :
    setMass w Sᶜ = (∑ v, w v) - setMass w S := by
  have hs : setMass w S + setMass w Sᶜ = ∑ v, w v := by
    unfold setMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ S <;> simp [hv]
  linarith

theorem completion_mass_mono {f g : V → ℝ} (hfg : ∀ v, f v ≤ g v) (S : Set V) :
    setMass f S ≤ setMass g S := by
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : v ∈ S <;> simp [hv, hfg v]

/-- At greedy stoppage the usable exterior capacity is constructed by scaling
the low-degree remainder. The independent maximum is a visible set property. -/
theorem completion_low_degree_capacity (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (a : ℝ) (ha : a < 1 / 2)
    (hmax : ∀ S : Set V, IndependentSet G S → setMass w S ≤ a)
    (B : V → ℝ) (hB : ∀ v, 0 ≤ B v ∧ B v ≤ w v) (hb : (∑ v, B v) < (1 : ℝ) / 2)
    (hstop : ∀ v, B v < w v → 1 / 2 - a < weightedDegree G B v) :
    ∃ D : V → ℝ, (∀ v, 0 ≤ D v ∧ B v + D v ≤ w v) ∧
      (∑ v, D v) = 1 - a - ∑ v, B v ∧
      ∀ v, 0 < D v → 1 / 2 - a < weightedDegree G B v ∧
        weightedDegree G B v ≤ (∑ u, B u) / 2 := by
  let C := highCrossSet G B Set.univ
  have hC : IndependentSet G C := highCrossSet_independent G hTF B (fun v => (hB v).1) Set.univ
  have hCmass := hmax C hC
  let rem : V → ℝ := fun v => w v - B v
  have hrnn (v : V) : 0 ≤ rem v := sub_nonneg.mpr (hB v).2
  have hrw (v : V) : rem v ≤ w v := by dsimp [rem]; linarith [(hB v).1]
  have hrmass : (∑ v, rem v) = 1 - ∑ v, B v := by
    dsimp [rem]
    rw [Finset.sum_sub_distrib, hw.2]
  let R := restricted rem Cᶜ
  have hRnn (v : V) : 0 ≤ R v := by
    by_cases hv : v ∈ Cᶜ <;> simp [R, restricted, hv, hrnn v]
  have hRrem (v : V) : R v ≤ rem v := by
    by_cases hv : v ∈ Cᶜ <;> simp [R, restricted, hv, hrnn v]
  have hRmass : 1 - a - (∑ v, B v) ≤ ∑ v, R v := by
    change 1 - a - (∑ v, B v) ≤ setMass rem Cᶜ
    rw [completion_mass_partition, hrmass]
    have hc := le_trans (completion_mass_mono hrw C) hCmass
    linarith
  have hd : 0 < 1 - a - ∑ v, B v := by linarith
  have hRpos : 0 < ∑ v, R v := lt_of_lt_of_le hd hRmass
  let t := (1 - a - ∑ v, B v) / (∑ v, R v)
  have ht0 : 0 < t := div_pos hd hRpos
  have ht1 : t ≤ 1 := (div_le_one hRpos).mpr hRmass
  refine ⟨fun v => t * R v, ?_, ?_, ?_⟩
  · intro v
    constructor
    · exact mul_nonneg ht0.le (hRnn v)
    · have htR : t * R v ≤ R v := by
        have h := mul_le_mul_of_nonneg_right ht1 (hRnn v)
        simpa only [one_mul] using h
      calc
        B v + t * R v ≤ B v + rem v := add_le_add_left (le_trans htR (hRrem v)) _
        _ = w v := by dsimp [rem]; ring
  · rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ (ne_of_gt hRpos)
  · intro v hv
    have hRnz : R v ≠ 0 := by
      intro hz
      change 0 < t * R v at hv
      rw [hz, mul_zero] at hv
      exact (lt_irrefl (0 : ℝ)) hv
    have hRv : 0 < R v := lt_of_le_of_ne (hRnn v) (Ne.symm hRnz)
    have hvC : v ∉ C := by
      intro hc
      apply hRnz
      simp [R, restricted, hc]
    have hvR : R v = w v - B v := by simp [R, restricted, hvC, rem]
    have hstrict : B v < w v := by rw [hvR] at hRv; linarith
    refine ⟨hstop v hstrict, ?_⟩
    have hnot : ¬ (∑ u, B u) < 2 * weightedDegree G B v := by
      simpa [C, highCrossSet, setMass, crossDegree, weightedDegree] using hvC
    have hn := le_of_not_gt hnot
    linarith

/-- Complete by an independent neighbourhood of sufficient remaining mass. -/
theorem completion_neighborhood_half (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (B D : V → ℝ) (hB : ∀ v, 0 ≤ B v) (hD : ∀ v, 0 ≤ D v)
    (hcap : ∀ v, B v + D v ≤ w v) (hb : (∑ v, B v) < (1 : ℝ) / 2)
    (hdeg : ∀ v, 0 < D v → weightedDegree G B v ≤ (∑ u, B u) / 2)
    (z : V) (hz : 1 / 2 - (∑ v, B v) ≤ setMass D (neighborSites G z)) :
    ∃ f, PhysicalHalf w f ∧ energy G f ≤ energy G B +
      ((∑ v, B v) / 2) * (1 / 2 - ∑ v, B v) := by
  let R := restricted D (neighborSites G z)
  have hRnn (v : V) : 0 ≤ R v := by
    by_cases hv : v ∈ neighborSites G z <;> simp [R, restricted, hv, hD v]
  have hRD (v : V) : R v ≤ D v := by
    by_cases hv : v ∈ neighborSites G z <;> simp [R, restricted, hv, hD v]
  have hM : 0 < ∑ v, R v := by
    change 0 < setMass D (neighborSites G z)
    linarith
  let t := (1 / 2 - ∑ v, B v) / (∑ v, R v)
  have ht0 : 0 < t := div_pos (by linarith) hM
  have ht1 : t ≤ 1 := (div_le_one hM).mpr hz
  let g : V → ℝ := fun v => t * R v
  have hgnn (v : V) : 0 ≤ g v := mul_nonneg ht0.le (hRnn v)
  have hgD (v : V) : g v ≤ D v := by
    have h := mul_le_mul_of_nonneg_right ht1 (hRnn v)
    exact le_trans (by simpa only [one_mul] using h) (hRD v)
  have hgSum : (∑ v, g v) = 1 / 2 - ∑ v, B v := by
    dsimp [g]
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ (ne_of_gt hM)
  have hgE : energy G g = 0 := by
    dsimp [g, R]
    rw [energy_scale, energy_restricted_independent G D _ (neighborhood_independent G hTF z)]
    ring
  have hi : interaction G B g ≤ ((∑ v, B v) / 2) * (1 / 2 - ∑ v, B v) := by
    rw [interaction_eq_degree_sum]
    have hp (v : V) : g v * weightedDegree G B v ≤ ((∑ u, B u) / 2) * g v := by
      by_cases hv : 0 < D v
      · have h := mul_le_mul_of_nonneg_left (hdeg v hv) (hgnn v)
        simpa only [mul_comm] using h
      · have hzero : D v = 0 := le_antisymm (le_of_not_gt hv) (hD v)
        have hgz : g v = 0 := le_antisymm (by simpa [hzero] using hgD v) (hgnn v)
        simp [hgz]
    have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hp v
    rwa [← Finset.mul_sum, hgSum] at hs
  refine ⟨fun v => B v + g v, ⟨?_, ?_⟩, ?_⟩
  · intro v
    exact ⟨add_nonneg (hB v) (hgnn v), le_trans (add_le_add_left (hgD v) _) (hcap v)⟩
  · rw [Finset.sum_add_distrib, hgSum]
    ring
  · have he := energy_affine G B g 1
    simp only [one_mul, one_pow, hgE, mul_zero, add_zero] at he
    rw [he]
    exact add_le_add_left hi (energy G B)

theorem first_completion_cost_bound (a b : ℝ) (ha : a ≤ 1 / 2) (hb : a ≤ b) :
    (1 / 2 - a) * (b - a) + (b / 2) * (1 / 2 - b) ≤ completionPsi a := by
  by_cases hc : a ≤ 3 / 8
  · simp only [completionPsi, if_pos hc]
    nlinarith [sq_nonneg (b - 3 / 4 + a)]
  · simp only [completionPsi, if_neg hc, if_pos ha]
    have hpos : 0 ≤ (b + 3 * a) / 2 - 3 / 4 := by linarith
    have hp := mul_nonneg (sub_nonneg.mpr hb) hpos
    nlinarith only [hp]

theorem completion_degree_le_mass (G : SimpleGraph V) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    (v : V) : weightedDegree G f v ≤ ∑ u, f u := by
  apply Finset.sum_le_sum
  intro u _
  by_cases h : G.Adj v u <;> simp [h, hf u]

theorem completion_interaction_mass_bound (G : SimpleGraph V) (f g : V → ℝ)
    (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 ≤ g v) :
    interaction G f g ≤ (∑ v, f v) * ∑ v, g v := by
  rw [interaction_eq_degree_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left (completion_degree_le_mass G f hf v) (hg v)

/-- The second physical completion is constructed pointwise, before averaging
over its root. No claimed averaged or psi bound is a premise. -/
theorem completion_small_neighborhood_half (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (B D : V → ℝ) (hB : ∀ v, 0 ≤ B v) (hD : ∀ v, 0 ≤ D v)
    (hcap : ∀ v, B v + D v ≤ w v)
    (hd : 1 / 2 - (∑ v, B v) < ∑ v, D v)
    (hdeg : ∀ v, 0 < D v → weightedDegree G B v ≤ (∑ u, B u) / 2)
    (z : V) (hz : setMass D (neighborSites G z) < 1 / 2 - (∑ v, B v)) :
    ∃ f, PhysicalHalf w f ∧ energy G f ≤ energy G B +
      interaction G B (restricted D (neighborSites G z)) +
      ((∑ v, B v) / 2) * (1 / 2 - (∑ v, B v) - setMass D (neighborSites G z)) +
      setMass D (neighborSites G z) * (1 / 2 - (∑ v, B v) - setMass D (neighborSites G z)) +
      (1 / 2 - (∑ v, B v) - setMass D (neighborSites G z)) ^ 2 / 4 := by
  let E := restricted D (neighborSites G z)
  let F := restricted D (neighborSites G z)ᶜ
  let r := setMass D (neighborSites G z)
  let h := (1 : ℝ) / 2 - ∑ v, B v
  let d := ∑ v, D v
  have hEnn (v : V) : 0 ≤ E v := by
    by_cases hv : v ∈ neighborSites G z <;> simp [E, restricted, hv, hD v]
  have hFnn (v : V) : 0 ≤ F v := by
    by_cases hv : v ∈ (neighborSites G z)ᶜ <;> simp [F, restricted, hv, hD v]
  have hFD (v : V) : F v ≤ D v := by
    by_cases hv : v ∈ (neighborSites G z)ᶜ <;> simp [F, restricted, hv, hD v]
  have hEF (v : V) : E v + F v = D v := by
    by_cases hv : v ∈ neighborSites G z <;> simp [E, F, restricted, hv]
  have hEm : (∑ v, E v) = r := rfl
  have hFm : (∑ v, F v) = d - r := completion_mass_partition D (neighborSites G z)
  have hden : 0 < d - r := by dsimp [d, r, h] at *; linarith
  let t := (h - r) / (d - r)
  have ht0 : 0 ≤ t := div_nonneg (by dsimp [h, r]; linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by dsimp [h, d]; linarith)
  have ht : t * (d - r) = h - r := div_mul_cancel₀ _ (ne_of_gt hden)
  let g : V → ℝ := fun v => E v + t * F v
  have hgnn (v : V) : 0 ≤ g v := add_nonneg (hEnn v) (mul_nonneg ht0 (hFnn v))
  have hgD (v : V) : g v ≤ D v := by
    have hs := mul_le_mul_of_nonneg_right ht1 (hFnn v)
    calc
      g v ≤ E v + F v := by dsimp [g]; simpa only [one_mul] using add_le_add_left hs (E v)
      _ = D v := hEF v
  have hgm : (∑ v, g v) = h := by
    simp only [g, Finset.sum_add_distrib, ← Finset.mul_sum, hEm, hFm]
    linarith only [ht]
  have hEE : energy G E = 0 := energy_restricted_independent G D _ (neighborhood_independent G hTF z)
  have hEFbound : interaction G E F ≤ r * (d - r) := by
    simpa only [hEm, hFm] using completion_interaction_mass_bound G E F hEnn hFnn
  have hFEbound : energy G F ≤ (d - r) ^ 2 / 4 := by
    simpa only [hFm] using weighted_mantel G hTF F hFnn
  have hgE : energy G g ≤ r * (h - r) + (h - r) ^ 2 / 4 := by
    have he := energy_affine G E F t
    have h1 := mul_le_mul_of_nonneg_left hEFbound ht0
    have h2 := mul_le_mul_of_nonneg_left hFEbound (sq_nonneg t)
    have hid1 : t * (r * (d - r)) = r * (h - r) := by
      calc
        _ = r * (t * (d - r)) := by ring
        _ = r * (h - r) := by rw [ht]
    have hid2 : t ^ 2 * ((d - r) ^ 2 / 4) = (h - r) ^ 2 / 4 := by
      calc
        _ = (t * (d - r)) ^ 2 / 4 := by ring
        _ = (h - r) ^ 2 / 4 := by rw [ht]
    change energy G (fun v => E v + t * F v) ≤ _
    rw [he, hEE, zero_add]
    rw [hid1] at h1
    rw [hid2] at h2
    exact add_le_add h1 h2
  have hBF : interaction G B F ≤ ((∑ v, B v) / 2) * (d - r) := by
    rw [interaction_eq_degree_sum]
    have hp (v : V) : F v * weightedDegree G B v ≤ ((∑ u, B u) / 2) * F v := by
      by_cases hv : 0 < D v
      · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hdeg v hv) (hFnn v)
      · have hDz : D v = 0 := le_antisymm (le_of_not_gt hv) (hD v)
        have hFz : F v = 0 := le_antisymm (by simpa [hDz] using hFD v) (hFnn v)
        simp [hFz]
    have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hp v
    rwa [← Finset.mul_sum, hFm] at hs
  have hi : interaction G B g ≤ interaction G B E + ((∑ v, B v) / 2) * (h - r) := by
    have hid : interaction G B g = interaction G B E + t * interaction G B F := by
      simp only [interaction_eq_degree_sum, g, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hid]
    have hs := mul_le_mul_of_nonneg_left hBF ht0
    have hm : t * (((∑ v, B v) / 2) * (d - r)) = ((∑ v, B v) / 2) * (h - r) := by
      calc
        _ = ((∑ v, B v) / 2) * (t * (d - r)) := by ring
        _ = ((∑ v, B v) / 2) * (h - r) := by rw [ht]
    rw [hm] at hs
    exact add_le_add_left hs (interaction G B E)
  refine ⟨fun v => B v + g v, ⟨?_, ?_⟩, ?_⟩
  · intro v
    exact ⟨add_nonneg (hB v) (hgnn v), le_trans (add_le_add_left (hgD v) _) (hcap v)⟩
  · rw [Finset.sum_add_distrib, hgm]
    dsimp [h]
    ring
  · have he := energy_affine G B g 1
    simp only [one_mul, one_pow] at he
    rw [he]
    change energy G B + interaction G B g + energy G g ≤
      energy G B + interaction G B E + ((∑ v, B v) / 2) * (h - r) + r * (h - r) + (h - r) ^ 2 / 4
    simpa only [add_assoc] using add_le_add (add_le_add_left hi (energy G B)) hgE

theorem completion_interaction_comm (G : SimpleGraph V) (f g : V → ℝ) :
    interaction G f g = interaction G g f := by
  unfold interaction
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> ring

theorem completion_root_mean (B A : V → ℝ) :
    lawMean (normalizedOn B Set.univ) A = lawMean B A / (∑ v, B v) := by
  have hn : normalizedOn B Set.univ = fun v => B v / (∑ u, B u) := by
    funext v
    simp [normalizedOn, restricted, setMass]
  rw [hn]
  unfold lawMean
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem completion_degree_pair (G : SimpleGraph V) (B D : V → ℝ) :
    lawMean B (weightedDegree G D) = lawMean D (weightedDegree G B) := by
  change (∑ v, B v * weightedDegree G D v) = ∑ v, D v * weightedDegree G B v
  rw [← interaction_eq_degree_sum G D B, completion_interaction_comm G D B,
    interaction_eq_degree_sum]

theorem completion_root_first_moment (G : SimpleGraph V) (B D : V → ℝ) :
    lawMean (normalizedOn B Set.univ) (weightedDegree G D) =
      lawMean D (weightedDegree G B) / (∑ v, B v) := by
  rw [completion_root_mean, completion_degree_pair]

theorem completion_root_interaction_degree (G : SimpleGraph V) (B D : V → ℝ) (z : V) :
    interaction G B (restricted D (neighborSites G z)) =
      weightedDegree G (fun v => D v * weightedDegree G B v) z := by
  rw [interaction_eq_degree_sum]
  change (∑ v, restricted D (neighborSites G z) v * weightedDegree G B v) =
    ∑ v, if G.Adj z v then D v * weightedDegree G B v else 0
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : G.Adj z v <;> simp [restricted, neighborSites, hv]

theorem completion_root_second_moment (G : SimpleGraph V) (B D : V → ℝ) :
    lawMean (normalizedOn B Set.univ) (fun z => interaction G B (restricted D (neighborSites G z))) =
      lawMean D (fun v => (weightedDegree G B v) ^ 2) / (∑ v, B v) := by
  rw [completion_root_mean]
  have hn : lawMean B (fun z => interaction G B (restricted D (neighborSites G z))) =
      lawMean D (fun v => (weightedDegree G B v) ^ 2) := by
    simp only [completion_root_interaction_degree]
    rw [completion_degree_pair]
    unfold lawMean
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hn]

theorem completion_mean_square {pi : V → ℝ} (hpi : Normalized pi) (A : V → ℝ) :
    (lawMean pi A) ^ 2 ≤ lawMean pi (fun v => (A v) ^ 2) := by
  have hs : 0 ≤ lawMean pi (fun v => (A v - lawMean pi A) ^ 2) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hpi.1 v) (sq_nonneg _)
  have hp (v : V) : (A v - lawMean pi A) ^ 2 =
      (A v) ^ 2 - (2 * lawMean pi A) * A v + (lawMean pi A) ^ 2 := by ring
  have hid : lawMean pi (fun v => (A v - lawMean pi A) ^ 2) =
      lawMean pi (fun v => (A v) ^ 2) - (lawMean pi A) ^ 2 := by
    simp only [hp, lawMean_add, lawMean_sub, lawMean_smul, lawMean_const hpi]
    ring
  rw [hid] at hs
  linarith

theorem completion_average_scalar_bound (a b R : ℝ) (ha : (1 : ℝ) / 3 ≤ a)
    (hb : a ≤ b) (hR : R ≤ (1 - a - b) / 2) :
    (1 / 2 - a) * (b - a) + (b / 2) * (1 / 2 - b) + (1 / 2 - b) ^ 2 / 4 -
      (1 / 2 - a) * (1 - a - b) / 2 + (1 / 2 - a + (1 / 2 - b) / 2) * R -
      3 * R ^ 2 / 4 ≤ a * (1 / 2 - a) / 2 := by
  have hp1 := mul_nonneg (show 0 ≤ (1 - a - b) / 2 - R by linarith)
    (show 0 ≤ 1 / 2 - a + (1 / 2 - b) / 2 - (3 / 4) * ((1 - a - b) / 2 + R) by linarith)
  have hp2 := mul_nonneg (show 0 ≤ 3 * a - 1 by linarith) (sub_nonneg.mpr hb)
  nlinarith only [hp1, hp2, sq_nonneg (b - a)]

theorem completion_root_moment_bounds (G : SimpleGraph V) (B D : V → ℝ)
    (hD : ∀ v, 0 ≤ D v) (hb : 0 < ∑ v, B v) (k : ℝ)
    (hl : ∀ v, 0 < D v → k ≤ weightedDegree G B v)
    (hu : ∀ v, 0 < D v → weightedDegree G B v ≤ (∑ u, B u) / 2) :
    lawMean (normalizedOn B Set.univ) (weightedDegree G D) ≤ (∑ v, D v) / 2 ∧
    lawMean (normalizedOn B Set.univ) (fun z => interaction G B (restricted D (neighborSites G z))) ≤
      (k + (∑ v, B v) / 2) * lawMean (normalizedOn B Set.univ) (weightedDegree G D) -
        k * (∑ v, D v) / 2 := by
  have hp1 (v : V) : D v * weightedDegree G B v ≤ ((∑ u, B u) / 2) * D v := by
    by_cases hv : 0 < D v
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hu v hv) (hD v)
    · have hz : D v = 0 := le_antisymm (le_of_not_gt hv) (hD v)
      simp [hz]
  have hp2 (v : V) : D v * (weightedDegree G B v) ^ 2 ≤
      (k + (∑ u, B u) / 2) * (D v * weightedDegree G B v) -
        (k * (∑ u, B u) / 2) * D v := by
    by_cases hv : 0 < D v
    · have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hl v hv))
        (sub_nonpos.mpr (hu v hv))
      have hm := mul_nonpos_of_nonneg_of_nonpos (hD v) hp
      nlinarith only [hm]
    · have hz : D v = 0 := le_antisymm (le_of_not_gt hv) (hD v)
      simp [hz]
  have hs1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hp1 v
  have hs2 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hp2 v
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs1 hs2
  constructor
  · rw [completion_root_first_moment]
    apply (div_le_iff₀ hb).mpr
    change (∑ v, D v * weightedDegree G B v) ≤ (∑ v, D v) / 2 * (∑ v, B v)
    nlinarith only [hs1]
  · rw [completion_root_first_moment, completion_root_second_moment]
    apply (div_le_iff₀ hb).mpr
    have he : ((k + (∑ u, B u) / 2) * (lawMean D (weightedDegree G B) / (∑ u, B u)) -
        k * (∑ v, D v) / 2) * (∑ u, B u) =
        (k + (∑ u, B u) / 2) * lawMean D (weightedDegree G B) -
          (k * (∑ u, B u) / 2) * (∑ v, D v) := by
      field_simp [ne_of_gt hb]
      ring
    rw [he]
    exact hs2

theorem completion_blocked_case (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (a : ℝ) (ha : (1 : ℝ) / 3 ≤ a) (hah : a < 1 / 2)
    (B D : V → ℝ) (hB : ∀ v, 0 ≤ B v) (hD : ∀ v, 0 ≤ D v)
    (hcap : ∀ v, B v + D v ≤ w v) (hab : a ≤ ∑ v, B v)
    (hbh : (∑ v, B v) < (1 : ℝ) / 2)
    (hEB : energy G B ≤ (1 / 2 - a) * ((∑ v, B v) - a))
    (hDm : (∑ v, D v) = 1 - a - ∑ v, B v)
    (hl : ∀ v, 0 < D v → 1 / 2 - a < weightedDegree G B v)
    (hu : ∀ v, 0 < D v → weightedDegree G B v ≤ (∑ u, B u) / 2) :
    ∃ f, PhysicalHalf w f ∧ energy G f ≤ completionPsi a := by
  let b := ∑ v, B v
  let h := (1 : ℝ) / 2 - b
  let k := (1 : ℝ) / 2 - a
  by_cases hlarge : ∃ z, h ≤ setMass D (neighborSites G z)
  · obtain ⟨z, hz⟩ := hlarge
    obtain ⟨f, hf, he⟩ := completion_neighborhood_half G hTF B D hB hD hcap hbh hu z hz
    refine ⟨f, hf, le_trans ?_ (first_completion_cost_bound a b hah.le hab)⟩
    dsimp [b]
    linarith
  · have hsmall : ∀ z, setMass D (neighborSites G z) < h := by
      push_neg at hlarge
      exact hlarge
    have hb0 : 0 < b := by dsimp [b]; linarith
    let pi := normalizedOn B Set.univ
    have hpi : Normalized pi := normalizedOn_normalized B hB Set.univ (by simpa [setMass] using hb0)
    let R := lawMean pi (weightedDegree G D)
    let I := lawMean pi (fun z => interaction G B (restricted D (neighborSites G z)))
    let S := lawMean pi (fun z => (weightedDegree G D z) ^ 2)
    have hm := completion_root_moment_bounds G B D hD hb0 k (fun v hv => (hl v hv).le) hu
    have hR : R ≤ (1 - a - b) / 2 := by simpa only [hDm] using hm.1
    have hI : I ≤ (k + b / 2) * R - k * (1 - a - b) / 2 := by simpa only [hDm] using hm.2
    have hS : R ^ 2 ≤ S := completion_mean_square hpi (weightedDegree G D)
    let Q : V → ℝ := fun z => k * (b - a) + (b / 2) * h + h ^ 2 / 4 +
      interaction G B (restricted D (neighborSites G z)) +
      (h / 2 - b / 2) * weightedDegree G D z - 3 / 4 * (weightedDegree G D z) ^ 2
    have hmean : lawMean pi Q = k * (b - a) + (b / 2) * h + h ^ 2 / 4 + I +
        (h / 2 - b / 2) * R - 3 / 4 * S := by
      dsimp [Q]
      simp only [lawMean_add, lawMean_sub, lawMean_smul, lawMean_const hpi]
      rfl
    have hmeanBound : lawMean pi Q ≤
        k * (b - a) + (b / 2) * h + h ^ 2 / 4 - k * (1 - a - b) / 2 +
          (k + h / 2) * R - 3 * R ^ 2 / 4 := by nlinarith only [hmean, hI, hS]
    have hscalar := completion_average_scalar_bound a b R ha hab hR
    have hQ : lawMean pi Q ≤ completionPsi a :=
      le_trans (le_trans hmeanBound hscalar) (completionPsi_basic_lower a hah.le)
    obtain ⟨z, _, hz⟩ := exists_positive_mass_le_mean hpi Q
    have hd : 1 / 2 - (∑ v, B v) < ∑ v, D v := by rw [hDm]; linarith
    obtain ⟨f, hf, he⟩ := completion_small_neighborhood_half G hTF B D hB hD hcap hd hu z (hsmall z)
    have hEq : Q z = k * (b - a) + interaction G B (restricted D (neighborSites G z)) +
        (b / 2) * (h - setMass D (neighborSites G z)) +
        setMass D (neighborSites G z) * (h - setMass D (neighborSites G z)) +
        (h - setMass D (neighborSites G z)) ^ 2 / 4 := by
      dsimp [Q]
      simp only [neighbor_mass]
      ring
    refine ⟨f, hf, le_trans ?_ (le_trans hz hQ)⟩
    rw [hEq]
    change energy G f ≤ _ at he ⊢
    dsimp [b, h, k] at *
    linarith

theorem completionPsi_nonnegative (a : ℝ) (ha : (1 : ℝ) / 3 ≤ a) : 0 ≤ completionPsi a := by
  by_cases hh : a ≤ 1 / 2
  · have hp := mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ 1 / 2 - a by linarith)
    have h := completionPsi_basic_lower a hh
    nlinarith only [hp, h]
  · have hc : ¬ a ≤ (3 : ℝ) / 8 := by linarith
    simpa only [completionPsi, if_neg hc, if_neg hh] using le_refl (0 : ℝ)

/-- Full independent-set completion, over the same real capacities. -/
theorem independent_completion (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (v : ℝ) (hv : (1 : ℝ) / 3 ≤ v)
    (A0 : Set V) (hA0 : IndependentSet G A0) (hvA : v ≤ setMass w A0) :
    ∃ f, PhysicalHalf w f ∧ energy G f ≤ completionPsi v := by
  obtain ⟨A, hA, hmax⟩ := maximum_independent_set_exists G w
  let a := setMass w A
  have hva : v ≤ a := le_trans hvA (hmax A0 hA0)
  have ha : (1 : ℝ) / 3 ≤ a := le_trans hv hva
  by_cases hah : (1 : ℝ) / 2 ≤ a
  · obtain ⟨f, hf, he⟩ := independent_set_half_zero G hw A hA hah
    exact ⟨f, hf, by rw [he]; exact completionPsi_nonnegative v hv⟩
  · have hah : a < 1 / 2 := lt_of_not_ge hah
    obtain ⟨B, hB, hab, hbh, hEB, hstop⟩ := independent_completion_greedy_prefix G hw A hA hah.le
    have hmono := completionPsi_antitone v a hv hva hah.le
    by_cases hh : (∑ u, B u) = (1 : ℝ) / 2
    · refine ⟨B, ⟨hB, hh⟩, le_trans ?_ hmono⟩
      exact greedy_full_half_cost a (∑ u, B u) (energy G B) ha hah.le hh hEB
    · have hbh' : (∑ u, B u) < (1 : ℝ) / 2 := lt_of_le_of_ne hbh hh
      have hstop' : ∀ z, B z < w z → 1 / 2 - a < weightedDegree G B z :=
        (hstop.resolve_left hh)
      obtain ⟨D, hD, hDm, hdeg⟩ := completion_low_degree_capacity G hTF hw a hah hmax B hB hbh' hstop'
      obtain ⟨f, hf, he⟩ := completion_blocked_case G hTF a ha hah B D
        (fun z => (hB z).1) (fun z => (hD z).1) (fun z => (hD z).2) hab hbh' hEB hDm
        (fun z hz => (hdeg z hz).1) (fun z hz => (hdeg z hz).2)
      exact ⟨f, hf, le_trans he hmono⟩

end Erdos128

#print axioms Erdos128.proportional_set_half
#print axioms Erdos128.independent_set_half_zero
#print axioms Erdos128.independent_mass_lt_half_of_obstruction
#print axioms Erdos128.maximum_independent_set_exists
#print axioms Erdos128.energy_addAt
#print axioms Erdos128.greedy_prefix_finset
#print axioms Erdos128.independent_completion_greedy_prefix
#print axioms Erdos128.greedy_full_half_cost
#print axioms Erdos128.completion_low_degree_capacity
#print axioms Erdos128.completion_neighborhood_half
#print axioms Erdos128.first_completion_cost_bound
#print axioms Erdos128.completion_small_neighborhood_half
#print axioms Erdos128.completionPsi_antitone
#print axioms Erdos128.completion_root_first_moment
#print axioms Erdos128.completion_root_second_moment
#print axioms Erdos128.completion_mean_square
#print axioms Erdos128.completion_average_scalar_bound
#print axioms Erdos128.completion_root_moment_bounds
#print axioms Erdos128.completion_blocked_case
#print axioms Erdos128.independent_completion
