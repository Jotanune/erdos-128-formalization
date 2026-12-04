import Main_ColoredGeoTable
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing
noncomputable section

def geoCombination {K : Type} (tbl : GeometricTable K) (a b : PairKind→ℝ) (tag : ℕ) (key : K):ℝ:=
  ∑ k,∑ l,(a k*b l)*((tbl.count k l tag key:ℝ)/2880)

theorem physical_product_rows {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (E : I→I→Prop) [DecidableRel E] (S : Finset I) (tbl : GeometricTable K) (sy : Symmetric E)
    (ir : Irreflexive E) (tf : PathStructure.TriangleFree E) (w : V I) (hw : capacities w) :
    ∃ assign : (Fin 6→I)→K,
      (∀ u,∃ s,observation E S u=renameSix (tbl.representative (assign u)) s) ∧
      ∀ (a b : PairKind→ℝ) (tag : ℕ),
      average (typeMass (sample w 6) assign) (geoCombination tbl a b tag)=
        (∑ k,a k*geoValue (matrixOf E) w S k)*(∑ l,b l*geoValue (matrixOf E) w S l)*
        average (productLaw w w) (pairClass E S tag) := by
  obtain ⟨assign,model,entry⟩:=physical_geometric_table E S tbl sy ir tf w hw
  refine ⟨assign,model,?_⟩
  intro a b tag
  unfold geoCombination
  simp_rw [avg_sum,avg_scale,entry]
  rw [sum_mul_sum,Finset.sum_mul];apply sum_congr rfl;intro k _
  rw [sum_mul];apply sum_congr rfl;intro l _;ring

theorem product_row_nonnegative {I : Type} [Fintype I] [DecidableEq I] (E : I→I→Prop) [DecidableRel E]
    (w : V I) (hw : capacities w) (S : Finset I) (a b : PairKind→ℝ) (tag : ℕ)
    (left : 0≤∑ k,a k*geoValue (matrixOf E) w S k) (right : 0≤∑ k,b k*geoValue (matrixOf E) w S k) :
    0≤(∑ k,a k*geoValue (matrixOf E) w S k)*(∑ k,b k*geoValue (matrixOf E) w S k)*
        average (productLaw w w) (pairClass E S tag) := by
  apply mul_nonneg (mul_nonneg left right)
  apply sum_nonneg;intro i _
  exact mul_nonneg ((product_probability hw hw).1 i) (by unfold pairClass;split <;> norm_num)
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.physical_product_rows
#print axioms SparseHalfSuite.ColoredCuts.product_row_nonnegative
