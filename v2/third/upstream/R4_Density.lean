import R4_Clones
import Mathlib.Analysis.SpecificLimits.Basic
open Finset Filter Topology R3Spectral
namespace R4Sphere
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def counts (w : V ι) (keep : ι → Bool) (n : ℕ) (i : ι) : ℕ :=
  if keep i then ⌊((n:ℝ)+1)*w i⌋₊+1 else 0
def approxW (w : V ι) (keep : ι → Bool) (n : ℕ) (i : ι) :=
  (counts w keep n i:ℝ)/((n:ℝ)+1)
theorem tendsWeights (w : V ι) (keep : ι → Bool) (w0 : ∀ i,0≤w i)
    (miss : ∀ i,keep i=false → w i=0) :
    Tendsto (approxW w keep) atTop (𝓝 w) := by
  apply tendsto_pi_nhds.mpr;intro i
  have inv : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0):=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g:=fun _ : ℕ=>w i) (h:=fun n : ℕ=>w i+1/((n:ℝ)+1)) tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x:=w i)).add inv)
  · intro n
    by_cases h : keep i=true
    · simp [approxW,counts,h]
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [Nat.lt_floor_add_one (((n:ℝ)+1)*w i),mul_comm (w i) ((n:ℝ)+1)]
    · have h':keep i=false:=Bool.eq_false_iff.mpr h
      simp [approxW,counts,h',miss i h']
  · intro n
    by_cases h : keep i=true
    · simp [approxW,counts,h]
      apply (div_le_iff₀ (by positivity)).mpr
      have hh := Nat.floor_le (mul_nonneg (show 0≤(n:ℝ)+1 by positivity) (w0 i))
      have hn : (n:ℝ)+1≠0:=by positivity
      have ee : (w i+((n:ℝ)+1)⁻¹)*((n:ℝ)+1)=((n:ℝ)+1)*w i+1:=by
        rw [add_mul,inv_mul_cancel₀ hn,mul_comm (w i)]
      rw [ee]
      exact add_le_add_right hh 1
    · have h':keep i=false:=Bool.eq_false_iff.mpr h
      simp [approxW,counts,h',miss i h'];positivity

theorem positiveRationalDensity (w : V ι) (hw : w∈stdSimplex ℝ ι) :
    ∃ p : ℕ → ι → ℕ, (∀ n i,0<p n i) ∧
      Tendsto (fun n i=>(p n i:ℝ)/(∑ j,(p n j:ℝ))) atTop (𝓝 w) := by
  let k : ι → Bool:=fun _=>true
  refine ⟨counts w k,fun n i=>by simp [counts,k],?_⟩
  have a:=tendsWeights w k hw.1 (by simp [k])
  have b : Tendsto (fun n=>∑ j,approxW w k n j) atTop (𝓝 (1:ℝ)) := by
    rw [←hw.2];exact tendsto_finset_sum _ (fun j _=>tendsto_pi_nhds.mp a j)
  apply tendsto_pi_nhds.mpr;intro i
  have h:=(tendsto_pi_nhds.mp a i).div b one_ne_zero
  have eq (n : ℕ) : approxW w k n i/(∑ j,approxW w k n j) =
      (counts w k n i:ℝ)/(∑ j,(counts w k n j:ℝ)) := by
    unfold approxW
    simp only [div_eq_mul_inv,←Finset.sum_mul,mul_inv_rev]
    rw [inv_inv,mul_assoc,←mul_assoc (((n:ℝ)+1)⁻¹),inv_mul_cancel₀ (by positivity),one_mul]
  change Tendsto (fun n=>approxW w k n i / (∑ j,approxW w k n j)) atTop (𝓝 (w i/1)) at h
  simpa only [eq,div_one] using h

theorem scaleGood (A : M ι) (c a : ℝ) (ha : 0<a) (p : V ι) (g : Good A c p) :
    Good A c (fun i=>a*p i) := by
  obtain ⟨x,hx,m,e⟩:=g
  refine ⟨x,fun i h=>hx i ((mul_eq_zero.mp h).resolve_left ha.ne'),?_,?_⟩
  have E:=en_scale A p x a 1
  have M:=mass_scale p x a 1
  simp only [one_mul,one_pow,mul_one] at E M
  · rw [M]; exact mul_pos ha m
  · have E:=en_scale A p x a 1
    have M:=mass_scale p x a 1
    simp only [one_mul,one_pow,mul_one] at E M
    rw [E,M,←Finset.mul_sum]
    calc
      _ ≤ a^2*((c*∑ i,p i)*mass p x) := mul_le_mul_of_nonneg_left e (sq_nonneg _)
      _ = _ := by ring
end
end R4Sphere

#print axioms R4Sphere.positiveRationalDensity
