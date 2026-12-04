import Main_LayerIntegral
open Finset
namespace SparseHalfSuite.Coarea
noncomputable section

/-- An edge is charged when it crosses the level or has both endpoints above it and
of the same sign. The convention for sign zero only affects the initial endpoint. -/
def charged (x y t : ℝ) : Prop :=
  (t≤x^2 ∧ y^2<t) ∨ (t≤y^2 ∧ x^2<t) ∨ (t≤x^2 ∧ t≤y^2 ∧ 0≤x*y)
instance (x y t : ℝ) : Decidable (charged x y t) := Classical.propDecidable _

theorem edge_indicator (x y t : ℝ) : (if charged x y t then (1:ℝ) else 0)=edgeProfile x y t := by
  by_cases a : t≤x^2 <;> by_cases b : t≤y^2 <;> by_cases c : 0≤x*y <;>
    simp [charged,edgeProfile,indicator,le_max_iff,le_min_iff,a,b,c,lt_iff_not_ge]

theorem signless_coarea {I : Type} [Fintype I] (E : Finset (I×I)) (p : I×I→ℝ)
    (nonneg : ∀ e∈E,0≤p e) (z : I→ℝ) :
    let knots := (univ.image (fun i=>(z i)^2)).sort (·≤·)
    integral knots 0 (fun t=>∑ e∈E,p e*(if charged (z e.1) (z e.2) t then 1 else 0)) ≤
      Real.sqrt ((∑ e∈E,p e*(z e.1+z e.2)^2)*(∑ e∈E,p e*(|z e.1|+|z e.2|)^2)) := by
  classical
  let values := univ.image (fun i=>(z i)^2)
  let xs := values.sort (·≤·)
  have sorted : ((0:ℝ)::xs).Pairwise (·≤·) := by
    refine List.pairwise_cons.mpr ⟨?_,Finset.sort_sorted _ _⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp ((Finset.mem_sort _).mp hx)
    exact sq_nonneg _
  have listed i : (z i)^2∈xs := (Finset.mem_sort _).mpr (mem_image_of_mem _ (mem_univ i))
  dsimp only
  simp only [edge_indicator]
  rw [weighted_integral E p (fun e=>edgeProfile (z e.1) (z e.2))]
  apply le_trans (sum_le_sum (g:=fun e=>p e*(|z e.1+z e.2| * (|z e.1|+|z e.2|))) ?_)
  · apply Real.le_sqrt_of_sq_le
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · intro e he;exact mul_nonneg (nonneg _ he) (sq_nonneg _)
    · intro e he;exact mul_nonneg (nonneg _ he) (sq_nonneg _)
    · intro e _;simp only [mul_pow,sq_abs];ring
  · intro e he
    apply mul_le_mul_of_nonneg_left _ (nonneg _ he)
    rw [edge_length sorted _ _ (listed _) (listed _)]
    apply edge_inequality
end
end SparseHalfSuite.Coarea
#print axioms SparseHalfSuite.Coarea.edge_indicator
#print axioms SparseHalfSuite.Coarea.signless_coarea
