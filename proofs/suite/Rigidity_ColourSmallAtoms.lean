import Rigidity_ColourPurchase
import Rigidity_ColourThreshold
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- A median atom is the only possible loss in buying a prefix. A diffuse law
gives 1/72, and a per-colour atom bound of 1/6 gives 5/288. -/
theorem three_colour_atom_cap (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (reg : ∀ᵐ x ∂μ,degree μ W x=1/3) (A : ℝ)
    (atoms : ∀ t : ℝ,μ.real (colourSlice μ W c 0 {t})≤A) :
    kernelBeta μ W≤1/72+A^2/8 := by
  let d := degree (μ.restrict (block c 1)) W
  have bounded x : d x∈Icc 0 1 := by
    have e := degree_range (μ.restrict (block c 1)) wm wb x
    rw [measureReal_restrict_apply_univ,three_colour_masses μ c col alpha] at e
    exact ⟨e.1,e.2.trans (by norm_num)⟩
  have room : 1/6≤μ.real (block c 0) := by rw [three_colour_masses μ c col alpha];norm_num
  obtain ⟨t,k,k0,k1,pay⟩ := fill_upper_quota μ (col 0).1 (measurable_degree _ wm) bounded (by norm_num : (0:ℝ)<1/6) room
  have buy := prefix_half_purchase μ wm wb sy tr c col alpha reg t k k0 k1 pay
  let a := μ.real (colourSlice μ W c 0 {t})
  change kernelBeta μ W≤1/72+k*a*(a-k*a)/2 at buy
  have square := mul_self_le_mul_self (show 0≤a from measureReal_nonneg) (atoms t)
  nlinarith only [buy,square,sq_nonneg (k*a-a/2)]

theorem three_colour_small_atoms (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (reg : ∀ᵐ x ∂μ,degree μ W x=1/3)
    (atoms : ∀ t : ℝ,μ.real (colourSlice μ W c 0 {t})≤1/6) : kernelBeta μ W≤5/288 := by
  have cap := three_colour_atom_cap μ wm wb sy tr c col alpha reg (1/6) atoms
  linarith only [cap]
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.three_colour_atom_cap
#print axioms SparseHalfSuite.Graphon.three_colour_small_atoms
