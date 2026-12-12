import Rigidity_KernelBookExpansion
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def relabelKernel (e : X ≃ᵐ X) (W : X×X→ℝ) (p : X×X) := W (e p.1,e p.2)

theorem relabel_physical (μ : Measure X) (e : X ≃ᵐ X) (pres : MeasurePreserving e μ μ)
    {f : X→ℝ} (hf : f∈physical μ) : f ∘ e∈physical μ :=
  ⟨(pres.integrable_comp_emb e.measurableEmbedding).mpr hf.1,pres.quasiMeasurePreserving.ae hf.2.1,
    (pres.integral_comp' f).trans hf.2.2⟩

theorem relabel_energy (μ : Measure X) [IsFiniteMeasure μ] (e : X ≃ᵐ X)
    (pres : MeasurePreserving e μ μ) (W : X×X→ℝ) (f : X→ℝ) :
    kernelEnergy μ (relabelKernel e W) (f ∘ e)=kernelEnergy μ W f := by
  let ep := e.prodCongr e
  have hp : MeasurePreserving ep (μ.prod μ) (μ.prod μ) := pres.prod pres
  exact congrArg (· / 2) (hp.integral_comp' (fun p=>W p*(f p.1*f p.2)))

theorem relabel_minimum (μ : Measure X) [IsFiniteMeasure μ] (e : X ≃ᵐ X)
    (pres : MeasurePreserving e μ μ) (W : X×X→ℝ) : kernelBeta μ (relabelKernel e W)=kernelBeta μ W := by
  apply congrArg sInf
  ext t;constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨f ∘ e.symm,relabel_physical μ e.symm pres.symm hf,?_⟩
    have eq := relabel_energy μ e pres W (f ∘ e.symm)
    simpa [Function.comp_def] using eq.symm
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f ∘ e,relabel_physical μ e pres hf,relabel_energy μ e pres W f⟩

theorem relabel_moments (μ : Measure X) [IsFiniteMeasure μ] (e : X ≃ᵐ X)
    (pres : MeasurePreserving e μ μ) (W : X×X→ℝ) (n : ℕ) (b : Bool) :
    starDensity μ (relabelKernel e W) n=starDensity μ W n ∧
    bookDensity μ (relabelKernel e W) b n=bookDensity μ W b n := by
  have d x : degree μ (relabelKernel e W) x=degree μ W (e x) :=
    pres.integral_comp' (fun z=>W (e x,z))
  have k p : commonDegree μ (relabelKernel e W) p=commonDegree μ W (e p.1,e p.2) :=
    pres.integral_comp' (fun z=>W (e p.1,z)*W (e p.2,z))
  let ep := e.prodCongr e
  have hp : MeasurePreserving ep (μ.prod μ) (μ.prod μ) := pres.prod pres
  simp only [starDensity,bookDensity,star_power,book_power,d,k]
  exact ⟨pres.integral_comp' (fun x=>degree μ W x^n),
    hp.integral_comp' (fun p=>(if b then W p else 1)*commonDegree μ W p^n)⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.relabel_physical
#print axioms SparseHalfSuite.Graphon.relabel_energy
#print axioms SparseHalfSuite.Graphon.relabel_minimum
#print axioms SparseHalfSuite.Graphon.relabel_moments
