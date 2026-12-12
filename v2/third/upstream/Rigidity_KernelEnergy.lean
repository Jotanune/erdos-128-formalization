import Rigidity_Fubini
import HalfEnergy

open MeasureTheory Set Filter Finset R3Spectral
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X I : Type} [MeasurableSpace X] [Fintype I]

def block (c : X → I) (i : I) := {x | c x = i}
def occupation (μ : Measure X) (c : X → I) (f : X → ℝ) (i : I) :=
  ∫ x in block c i, f x ∂μ
def kernelEnergy (μ : Measure X) (W : X × X → ℝ) (f : X → ℝ) :=
  (∫ p, W p * (f p.1 * f p.2) ∂(μ.prod μ)) / 2

theorem block_integral (μ : Measure X) (c : X → I) (hc : ∀ i, MeasurableSet (block c i))
    {f : X → ℝ} (hf : Integrable f μ) (k : I → ℝ) :
    (∫ x, k (c x) * f x ∂μ) = ∑ i, k i * occupation μ c f i := by
  classical
  let g (i : I) := (block c i).indicator (fun x => k i * f x)
  have identity x : k (c x)*f x = ∑ i, g i x := by
    rw [Finset.sum_eq_single (c x)]
    · simp [g,block]
    · intro i _ ne
      simp [g,block,Ne.symm ne]
    · simp
  simp_rw [identity]
  rw [integral_finset_sum _ (fun i _ => (hf.const_mul (k i)).indicator (hc i))]
  apply sum_congr rfl
  intro i _
  rw [show (∫ x, g i x ∂μ) = ∫ x in block c i, k i * f x ∂μ from integral_indicator (hc i)]
  exact integral_const_mul _ _

theorem block_energy (μ : Measure X) [IsFiniteMeasure μ] (c : X → I)
    (hc : ∀ i, MeasurableSet (block c i)) (A : M I) {f : X → ℝ} (hf : Integrable f μ) :
    kernelEnergy μ (fun p => A (c p.1) (c p.2)) f = energy A (occupation μ c f) := by
  let cp := fun p : X × X => (c p.1,c p.2)
  have rect (i : I × I) : block cp i = block c i.1 ×ˢ block c i.2 := by
    ext p
    exact Prod.mk_inj
  have hm (i : I × I) : MeasurableSet (block cp i) := (rect i) ▸ (hc i.1).prod (hc i.2)
  have mass (i : I × I) : occupation (μ.prod μ) cp (fun p => f p.1*f p.2) i =
      occupation μ c f i.1 * occupation μ c f i.2 := by
    unfold occupation
    rw [rect]
    exact setIntegral_prod_mul .. 
  change (∫ p, A (cp p).1 (cp p).2 * (f p.1*f p.2) ∂(μ.prod μ)) / 2 = _
  rw [block_integral (μ.prod μ) cp hm (hf.mul_prod hf) (fun i => A i.1 i.2)]
  simp_rw [mass]
  unfold energy R4Rounding.cost form row
  rw [Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  ring

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.block_integral
#print axioms SparseHalfSuite.Graphon.block_energy

