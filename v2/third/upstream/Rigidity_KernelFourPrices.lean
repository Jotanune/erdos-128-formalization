import Rigidity_KernelIndependence
import Rigidity_KernelCountableBlocks
import Rigidity_TraceHost

open MeasureTheory Set Filter Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction FiniteRows Pairs
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem class_capacities {I : Type} [Fintype I] (μ : Measure X) [IsProbabilityMeasure μ]
    (c : X → I) (hc : ∀ i, MeasurableSet (block c i)) : capacities (partMass μ c) := by
  refine ⟨fun _ => ENNReal.toReal_nonneg,?_⟩
  have eq := occupation_total μ c hc (integrable_const (μ := μ) (1:ℝ))
  simpa [occupation,partMass,setIntegral_const] using eq

theorem stable_of_upper (μ : Measure X) {W U : X × X → ℝ} (non : ∀ p, 0 ≤ W p)
    (dom : W ≤ᵐ[μ.prod μ] U) {S : Set X} (stable : stableSet μ U S) : stableSet μ W S := by
  refine ⟨stable.1,?_⟩
  filter_upwards [dom,stable.2] with p d h
  exact fun a b => le_antisymm (d.trans_eq (h a b)) (non _)

theorem measured_purchase (μ : Measure X) [IsProbabilityMeasure μ]
    (c : X → Fin 7) (hc : Measurable c) {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Set.Icc 0 1)
    (dom : W ≤ᵐ[μ.prod μ] fun p => matrixOf priceEdge (c p.1) (c p.2))
    (alpha : ∀ S, stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50 ≤ kernelBeta μ W)
    {u v z h : ℝ} (mass : ∀ i : Fin 6, partMass μ c i.castSucc = (![u,v,z,h,h,z] : Fin 6 → ℝ) i)
    (diagonal : 1/10 ≤ z) (cell : z+h=1/5) : u+v ≤ 1/5 := by
  have blocks (i : Fin 7) : MeasurableSet (block c i) := hc (measurableSet_singleton i)
  let A := matrixOf priceEdge
  let U := fun p : X × X => A (c p.1) (c p.2)
  have matrix : ∀ p, U p ∈ Set.Icc 0 1 := fun p => by simp [U,A,matrixOf];split_ifs <;> constructor <;> norm_num
  have above := beta_order μ hm (countable_model_measurable c blocks A) hw matrix dom
  have transfer := complete_kernel (W := U) μ c hc A Filter.EventuallyEq.rfl
  have low : 1/50 ≤ SparseHalfSuite.beta A (partMass μ c) := beta.trans (above.trans_eq transfer)
  have cap := class_capacities μ c blocks
  have num : ∀ i : Fin 6, push id (partMass μ c) i.castSucc = (![u,v,z,h,h,z] : Fin 6 → ℝ) i := by
    intro i; simpa [push] using mass i
  have bills := four_cell_bills priceEdge (partMass μ c) cap id (fun _ _ edge => edge) num low
  let J : Finset (Fin 7) := {0,1,2}
  have pure : ∀ i ∈ J, ∀ j ∈ J, A i j = 0 := by
    intro i hi j hj
    have forbidden : ∀ i ∈ J, ∀ j ∈ J, ¬ priceEdge i j := by decide
    simp [A,matrixOf,forbidden i hi j hj]
  obtain ⟨S,ind,ms⟩ := lift_independent μ c blocks (A := A) (W := U) Filter.EventuallyEq.rfl J pure
  have price := alpha _ (stable_of_upper μ (fun p => (hw p).1) dom ind)
  rw [ms] at price
  have m0 : partMass μ c 0=u := mass 0
  have m1 : partMass μ c 1=v := mass 1
  have m2 : partMass μ c 2=z := mass 2
  have m3 : partMass μ c 3=h := mass 3
  have h0 := (cap.1 3).trans_eq m3
  apply purchase_mass diagonal cell h0 _ bills
  simpa [J,m0,m1,m2,add_assoc] using price

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.class_capacities
#print axioms SparseHalfSuite.Graphon.stable_of_upper
#print axioms SparseHalfSuite.Graphon.measured_purchase

