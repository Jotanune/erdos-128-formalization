import Main_RealCompletion
open Filter Topology
namespace SparseHalfSuite.KernelWindows
noncomputable section

/-- Cut-limit argument for the independence window. The neighborhood input applies
to a convergent sequence of finite graphs and therefore has the form actually used
by the two finite stability theorems. -/
theorem independence_window {G K : Type} [TopologicalSpace K] (embed : G→K)
    (alpha beta : K→ℝ) (models : K→Prop)
    (compactness : ∀ s : ℕ→G,∃ k : K,∃ φ : ℕ→ℕ,StrictMono φ ∧ Tendsto (fun n=>embed (s (φ n))) atTop (𝓝 k))
    (alpha_upper : ∀ (u : ℕ→K) (k : K) (z : ℕ→ℝ) (a : ℝ),Tendsto u atTop (𝓝 k) →
      Tendsto z atTop (𝓝 a) → (∀ n,z n≤alpha (u n)) → a≤alpha k)
    (continuity : Continuous beta)
    (completion : ∀ k,2/5≤alpha k → 1/50≤beta k → alpha k=2/5 ∧ beta k=1/50)
    (classification : ∀ k,alpha k=2/5 → beta k=1/50 → models k)
    (stability : ∀ (s : ℕ→G) (k : K),models k → Tendsto (fun n=>embed (s n)) atTop (𝓝 k) →
      ∀ᶠ n in atTop,beta (embed (s n))≤1/50) :
    ∃ ε : ℝ,0<ε ∧ ∀ g,2/5-ε≤alpha (embed g) → beta (embed g)≤1/50 := by
  by_contra! no
  have witnesses (n : ℕ) := no (1/((n:ℝ)+1)) (by positivity)
  choose s a b using witnesses
  obtain ⟨k,φ,inc,limit⟩ := compactness s
  have small := tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop
  have near : Tendsto (fun n=>2/5-1/((φ n:ℝ)+1)) atTop (𝓝 (2/5:ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(2/5:ℝ))).sub small
  have high := alpha_upper _ k _ _ limit near (fun n=>a (φ n))
  have bl := (continuity.tendsto k).comp limit
  have lower : (1/50:ℝ)≤beta k := le_of_tendsto_of_tendsto tendsto_const_nhds bl (Eventually.of_forall fun n=>(b (φ n)).le)
  obtain ⟨one,two⟩ := completion k high lower
  have neighborhood := stability (fun n=>s (φ n)) k (classification k one two) limit
  obtain ⟨n,h⟩ := neighborhood.exists
  exact (not_lt_of_ge h) (b (φ n))

/-- Uniform small-defect bound on a compact parameter family. The parameter and
kernel can be treated as one point in their product. -/
theorem defect_window {K : Type} [TopologicalSpace K] (defect beta : K→ℝ)
    (non : ∀ k,0≤defect k) (compactness : ∀ s : ℕ→K,∃ k : K,∃ φ : ℕ→ℕ,StrictMono φ ∧ Tendsto (s ∘ φ) atTop (𝓝 k))
    (cd : Continuous defect) (cb : Continuous beta) {t : ℝ} (zero : ∀ k,defect k=0 → beta k≤t)
    {target : ℝ} (gap : t<target) : ∃ η : ℝ,0<η ∧ ∀ k,defect k≤η → beta k<target := by
  by_contra! no
  have witnesses (n : ℕ) := no (1/((n:ℝ)+1)) (by positivity)
  choose s a b using witnesses
  obtain ⟨k,φ,inc,limit⟩ := compactness s
  have small := tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop
  have upper : defect k≤0 := le_of_tendsto_of_tendsto ((cd.tendsto k).comp limit) small (Eventually.of_forall fun n=>a (φ n))
  have lower : target≤beta k := le_of_tendsto_of_tendsto tendsto_const_nhds ((cb.tendsto k).comp limit) (Eventually.of_forall fun n=>b (φ n))
  exact (not_lt_of_ge lower) ((zero k (le_antisymm upper (non k))).trans_lt gap)
end
end SparseHalfSuite.KernelWindows
#print axioms SparseHalfSuite.KernelWindows.independence_window
#print axioms SparseHalfSuite.KernelWindows.defect_window
