import Rigidity_KernelOccupations
import Rigidity_ParityModel

open MeasureTheory Set R3Spectral
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X I : Type} [MeasurableSpace X] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def kernelBeta (μ : Measure X) (W : X × X → ℝ) :=
  sInf (kernelEnergy μ W '' physical μ)

theorem ae_energy (μ : Measure X) {U W : X × X → ℝ} (eq : U =ᵐ[μ.prod μ] W) (f : X → ℝ) :
    kernelEnergy μ U f = kernelEnergy μ W f := by
  unfold kernelEnergy
  apply congrArg (· / 2)
  exact integral_congr_ae (eq.mono fun _ h => congrArg (· * _) h)

theorem complete_kernel (μ : Measure X) [IsFiniteMeasure μ] (c : X → I) (hc : Measurable c)
    (A : M I) {W : X × X → ℝ}
    (eq : W =ᵐ[μ.prod μ] fun p => A (c p.1) (c p.2)) :
    kernelBeta μ W = beta A (partMass μ c) := by
  have hb (i : I) : MeasurableSet (block c i) := hc (measurableSet_singleton i)
  apply congrArg sInf
  ext t
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_, aggregate_half μ c hb hf, ((ae_energy μ eq f).trans (block_energy μ c hb A hf.1)).symm⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨f,hf,h⟩ := lift_half μ c hc hu
    exact ⟨f,hf,(ae_energy μ eq f).trans ((block_energy μ c hb A hf.1).trans (congrArg (energy A) h))⟩

theorem balanced_pentagon (μ : Measure X) [IsFiniteMeasure μ] (c : X → Fin 5) (hc : Measurable c)
    (masses : partMass μ c = Regular.uniform (Fin 5)) {W : X × X → ℝ}
    (eq : W =ᵐ[μ.prod μ] fun p => FiniteCheck.realMatrix FiniteCheck.Pentagon.adjacent (c p.1) (c p.2)) :
    kernelBeta μ W = 1/50 := by
  rw [complete_kernel μ c hc _ eq, masses, FiniteCheck.Pentagon.exact_half]

theorem balanced_petersen (μ : Measure X) [IsFiniteMeasure μ] (c : X → Fin 10) (hc : Measurable c)
    (masses : partMass μ c = Regular.uniform (Fin 10)) {W : X × X → ℝ}
    (eq : W =ᵐ[μ.prod μ] fun p => FiniteCheck.realMatrix FiniteCheck.Petersen.adjacent (c p.1) (c p.2)) :
    kernelBeta μ W = 1/50 := by
  rw [complete_kernel μ c hc _ eq, masses, FiniteCheck.Petersen.exact_half]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.ae_energy
#print axioms SparseHalfSuite.Graphon.complete_kernel
#print axioms SparseHalfSuite.Graphon.balanced_pentagon
#print axioms SparseHalfSuite.Graphon.balanced_petersen

