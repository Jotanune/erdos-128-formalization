import Rigidity_KernelCubeLabels
import Rigidity_KernelRecolour

open MeasureTheory Set Filter Finset R3Spectral
namespace SparseHalfSuite.Graphon
open CubePurchase
noncomputable section
variable {X : Type} [MeasurableSpace X]

def wordFlag (k : Fin 3) : Host → Bool := Sum.elim (fun i => bitAt i k) (fun _ => false)

theorem narrow_bit : ∀ w t k, wordFlag k (narrow w t) = true ↔ t = coreLabel ∧ bitAt w k = true := by decide

theorem marginals_cancel (a : Fin 8 → ℝ) (mass : ∑ j,a j=2/5)
    (half : ∀ k : Fin 3, (∑ j, if bitAt j k then a j else 0)=1/5) :
    Cube.bitX a = 0 ∧ Cube.bitY a=0 ∧ Cube.bitZ a=0 := by
  have x := half 0
  have y := half 1
  have z := half 2
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at mass x y z
  change a 0+(a 1+(a 2+(a 3+(a 4+(a 5+(a 6+a 7)))))) = 2/5 at mass
  change 0+(a 1+(0+(a 3+(0+(a 5+(0+a 7))))))=1/5 at x
  change 0+(0+(a 2+(a 3+(0+(0+(a 6+a 7))))))=1/5 at y
  change 0+(0+(0+(0+(a 4+(a 5+(a 6+a 7))))))=1/5 at z
  unfold Cube.bitX Cube.bitY Cube.bitZ
  exact ⟨by linarith,by linarith,by linarith⟩

theorem cube_marginals (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X}
    (K : X → ShoreLabel (Fin 3)) (hK : ∀ i, MeasurableSet (block K i))
    (core : block K coreLabel = A) (ma : μ.real A=2/5)
    (rest : partMass μ K restLabel=0) (ex : ∀ v,partMass μ K (outsideLabel v)=1/10)
    (s : Fin 3 → MeasSet X) (sub : ∀ k,(s k).val ⊆ A) (size : ∀ k, μ.real (s k).val=1/5) :
    let c := fun x => narrow (wordMap s x) (K x)
    let a := fun i => partMass μ c (.inl i)
    (∀ i, MeasurableSet (block c i)) ∧ partMass μ c = room a ∧
      (∑ j,a j = 2/5) ∧ Cube.bitX a=0 ∧ Cube.bitY a=0 ∧ Cube.bitZ a=0 := by
  classical
  letI : MeasurableSpace (ShoreLabel (Fin 3)) := ⊤
  letI : MeasurableSpace Host := ⊤
  let c := fun x => narrow (wordMap s x) (K x)
  let a := fun i : Fin 8 => partMass μ c (.inl i)
  have mk : Measurable K := measurable_to_countable' hK
  have mc : Measurable c := (measurable_of_countable (fun p : Fin 8 × ShoreLabel (Fin 3) => narrow p.1 p.2)).comp
    ((measurable_word s).prodMk mk)
  have hc (i) : MeasurableSet (block c i) := mc (measurableSet_singleton i)
  have key (x) : K x = coreLabel ↔ x ∈ A := by rw [←core];rfl
  have good : ∀ᵐ x ∂μ, K x ≠ restLabel := (positive_block_ae μ K).mono fun _ h eq => by rw [eq,rest] at h;exact (lt_irrefl _ h)
  have masses : partMass μ c = room a := by
    funext j
    rcases j with i|i
    · rfl
    · change μ.real (block c (.inr i)) = 1/10
      have eq : block c (.inr i) =ᵐ[μ] block K (outsideLabel (sideIndex i)) :=
        good.mono fun x h => propext ((narrow_blocks _ _ h).1 i)
      exact (congrArg ENNReal.toReal (measure_congr eq)).trans (ex _)
  have blockA : block (Sum.isLeft ∘ c) true = A := by
    ext x; exact (narrow_core _ _).trans (key x)
  have hmass := congrFun (recolour_masses μ c hc Sum.isLeft) true
  change μ.real (block (Sum.isLeft ∘ c) true) = _ at hmass
  rw [blockA,ma,masses] at hmass
  simp [push,Fintype.sum_sum_type,room] at hmass
  have total : ∑ i,a i = 2/5 := hmass.symm
  have marg (k : Fin 3) : (∑ j,if bitAt j k then a j else 0) = 1/5 := by
    have eq : block (wordFlag k ∘ c) true = (s k).val := by
      ext x
      exact (narrow_bit _ _ _).trans ⟨fun h => (word_bits s x k).mp h.2,
        fun h => ⟨(key x).mpr (sub k h),(word_bits s x k).mpr h⟩⟩
    have v := congrFun (recolour_masses μ c hc (wordFlag k)) true
    change μ.real (block (wordFlag k ∘ c) true) = _ at v
    rw [eq,size,masses] at v
    simpa [push,Fintype.sum_sum_type,room,wordFlag] using v.symm
  exact ⟨hc,masses,total,marginals_cancel a total marg⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.narrow_bit
#print axioms SparseHalfSuite.Graphon.marginals_cancel
#print axioms SparseHalfSuite.Graphon.cube_marginals

