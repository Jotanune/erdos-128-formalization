import Rigidity_KernelMonotone

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X I : Type} [MeasurableSpace X] [Countable I]

theorem block_series (μ : Measure X) (c : X → I) (hc : ∀ i, MeasurableSet (block c i))
    {f : X → ℝ} (hf : Integrable f μ) : HasSum (occupation μ c f) (∫ x, f x ∂μ) := by
  have dis : Pairwise (fun i j => Disjoint (block c i) (block c j)) :=
    fun _ _ n => Set.disjoint_left.mpr fun _ h k => n (h.symm.trans k)
  have full : (⋃ i, block c i) = univ := by ext x; simp [block]
  have h := hasSum_integral_iUnion hc dis (hf.integrableOn (s := ⋃ i, block c i))
  rwa [full,setIntegral_univ] at h

theorem countable_model_measurable (c : X → I) (hc : ∀ i, MeasurableSet (block c i))
    (A : I → I → ℝ) : Measurable (fun p : X × X => A (c p.1) (c p.2)) := by
  letI : MeasurableSpace (I × I) := ⊤
  let cp := fun p : X × X => (c p.1,c p.2)
  have cpM : Measurable cp := measurable_to_countable' fun i => by
    change MeasurableSet (block cp i)
    have e : block cp i = block c i.1 ×ˢ block c i.2 := by ext p; exact Prod.mk_inj
    rw [e];exact (hc _).prod (hc _)
  exact (measurable_of_countable (fun i : I × I => A i.1 i.2)).comp cpM

theorem countable_energy (μ : Measure X) [IsFiniteMeasure μ] (c : X → I)
    (hc : ∀ i, MeasurableSet (block c i)) (A : I → I → ℝ) (cap : ∀ i j, A i j ∈ Icc 0 1)
    {f : X → ℝ} (hf : Integrable f μ) :
    HasSum (fun i : I × I => A i.1 i.2 * (occupation μ c f i.1 * occupation μ c f i.2))
      (2*kernelEnergy μ (fun p => A (c p.1) (c p.2)) f) := by
  let cp := fun p : X × X => (c p.1,c p.2)
  have rect (i : I × I) : block cp i = block c i.1 ×ˢ block c i.2 := by ext p; exact Prod.mk_inj
  have hcp (i : I × I) : MeasurableSet (block cp i) := (rect i) ▸ (hc _).prod (hc _)
  have int := integrable_energy μ (countable_model_measurable c hc A) (fun p => cap (c p.1) (c p.2)) hf
  let g := fun p : X × X => A (c p.1) (c p.2) * (f p.1*f p.2)
  have part (i : I × I) : occupation (μ.prod μ) cp g i = A i.1 i.2*(occupation μ c f i.1*occupation μ c f i.2) := by
    unfold occupation
    rw [setIntegral_congr_fun (hcp i) (g := fun p => A i.1 i.2*(f p.1*f p.2)) (fun p h => by
      change A (cp p).1 (cp p).2 * _ = _;rw [show cp p = i from h]),
      integral_const_mul,rect,setIntegral_prod_mul]
  have series := block_series (μ.prod μ) cp hcp int
  change HasSum (occupation (μ.prod μ) cp g) (∫ p,g p ∂(μ.prod μ)) at series
  rw [funext part] at series
  convert series using 1
  dsimp [kernelEnergy,g]; ring

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.block_series
#print axioms SparseHalfSuite.Graphon.countable_model_measurable
#print axioms SparseHalfSuite.Graphon.countable_energy

