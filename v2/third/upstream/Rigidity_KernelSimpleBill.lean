import Rigidity_KernelCutBills

open MeasureTheory Set Filter Finset
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X I : Type} [MeasurableSpace X] [Fintype I]

def shade (s : Set X) (x : X) : ℝ := s.indicator (fun _ => (1:ℝ)) x

theorem shade_measurable {s : Set X} (hs : MeasurableSet s) : Measurable (shade s) := measurable_const.indicator hs
omit [MeasurableSpace X] in theorem shade_range (s : Set X) (x : X) : shade s x ∈ Set.Icc 0 1 := by
  by_cases h : x ∈ s <;> simp [shade,h]

def simpleBuy (s : I → MeasSet X) (u : I → ℝ) (x : X) := ∑ i,u i * shade (s i).val x

omit [MeasurableSpace X] in theorem shade_term (W : X × X → ℝ) (s t : Set X) (u v : ℝ) (p : X × X) :
    W p * ((u*shade s p.1)*(v*shade t p.2)) =
      (u*v)*(s ×ˢ t).indicator W p := by
  by_cases a : p.1 ∈ s <;> by_cases b : p.2 ∈ t <;> simp [shade,a,b]
  ring

theorem simple_mass (μ : Measure X) [IsFiniteMeasure μ] (s : I → MeasSet X) (u : I → ℝ) :
    (∫ x,simpleBuy s u x ∂μ) = ∑ i,u i*μ.real (s i).val := by
  have int (i : I) := ((integrable_const (μ := μ) (1:ℝ)).indicator (s i).property).const_mul (u i)
  unfold simpleBuy shade
  rw [integral_finset_sum _ (fun i _ => int i)]
  simp [shade,integral_const_mul,integral_indicator (s _).property,setIntegral_const]

theorem simple_cost (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Set.Icc 0 1) (s : I → MeasSet X) (u : I → ℝ) :
    kernelEnergy μ W (simpleBuy s u) = (∑ i,∑ j,(u i*u j)*rectangleBill μ W (s i).val (s j).val)/2 := by
  let B (i j : I) := ((s i).val ×ˢ (s j).val).indicator W
  let C (i j : I) (p : X × X) := (u i*u j)*B i j p
  have isum (p : X × X) : W p*(simpleBuy s u p.1*simpleBuy s u p.2) = ∑ i,∑ j,C i j p := by
    unfold simpleBuy
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => shade_term W _ _ _ _ p
  have int (i j : I) : Integrable (C i j) (μ.prod μ) :=
    ((bounded_integrable (μ.prod μ) hm hw).indicator ((s i).property.prod (s j).property)).const_mul _
  unfold kernelEnergy
  simp_rw [isum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => int i j))]
  congr 1
  apply sum_congr rfl;intro i _
  rw [integral_finset_sum _ (fun j _ => int i j)]
  apply sum_congr rfl;intro j _
  unfold C B rectangleBill
  rw [integral_const_mul,integral_indicator ((s i).property.prod (s j).property)]

theorem simple_physical (μ : Measure X) [IsFiniteMeasure μ] (s : I → MeasSet X) (u : I → ℝ)
    (dis : Pairwise fun i j => Disjoint (s i).val (s j).val)
    (bounds : ∀ i,u i ∈ Set.Icc 0 1) (quota : ∑ i,u i*μ.real (s i).val=1/2) : simpleBuy s u ∈ physical μ := by
  classical
  have int (i : I) := ((integrable_const (μ := μ) (1:ℝ)).indicator (s i).property).const_mul (u i)
  refine ⟨integrable_finset_sum _ (fun i _ => int i),Eventually.of_forall fun x => ?_,(simple_mass μ s u).trans quota⟩
  by_cases ex : ∃ i,x ∈ (s i).val
  · obtain ⟨i,hi⟩ := ex
    have row : simpleBuy s u x=u i := by
      unfold simpleBuy
      rw [sum_eq_single i (fun j _ n => by
        have miss : x ∉ (s j).val := fun h => Set.disjoint_left.mp (dis n) h hi
        simp [shade,miss]) (fun h => False.elim (h (mem_univ i)))]
      simp [shade,hi]
    rw [row];exact bounds i
  · simp [simpleBuy,shade,show ∀ i,x ∉ (s i).val from fun i h => ex ⟨i,h⟩]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.shade_measurable
#print axioms SparseHalfSuite.Graphon.shade_range
#print axioms SparseHalfSuite.Graphon.shade_term
#print axioms SparseHalfSuite.Graphon.simple_mass
#print axioms SparseHalfSuite.Graphon.simple_cost
#print axioms SparseHalfSuite.Graphon.simple_physical

