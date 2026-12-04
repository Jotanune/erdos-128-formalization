import Main_InducedDensityCut
import Main_ColoredPairs
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem restricted_shore (w : V I) (Y S : Finset I) : shore (shore w Y) S=shore w (Y∩S) := by
  funext i;by_cases y : i∈Y <;> by_cases s : i∈S <;> simp [shore,y,s]

/-- Keep the low-density estimate and the two orientations of the one-vertex flip
on a single secondary minimum. Marks may depend on the very vertex being moved. -/
theorem secondary_local_rows (A : M I) (tf : R4Sphere.TF A) {w : V I}
    (hw : capacities w) (Y : Finset I) (yp : 0<value w Y)
    (low : 2*energy A (shore w Y)/(value w Y)^2<2486/10000)
    (bcl : DensityCut (Set.Iio (2486/10000)) (1/25)) :
    ∃ U V : Finset I,U∪V=Y ∧ Disjoint U V ∧ value w U≤value w V ∧
      (∀ m : ℝ,0≤m → 0≤m*((value w Y)^2/25-energy A (shore w U)-energy A (shore w V))) ∧
      ∀ K : I→ℝ,(∀ i,0≤K i) →
        0≤∑ i,K i*(shore w U i*(row A (shore w V) i-row A (shore w U) i)) ∧
        0≤∑ i,K i*(shore w V i*(row A (shore w U) i-row A (shore w V) i)) := by
  classical
  obtain ⟨U,V,un,dis,small,cost,minimal⟩ := secondary_minimum_cut A tf hw Y yp low bcl
  let z := shore w Y
  have uY : U⊆Y := un ▸ subset_union_left
  have vY : V⊆Y := un ▸ subset_union_right
  have left : Y∩U=U := inter_eq_right.mpr uY
  have right : Y∩Uᶜ=V := by
    ext i;rw [←un];simp only [mem_inter,mem_union,mem_compl]
    constructor
    · rintro ⟨a|b,c⟩
      · exact False.elim (c a)
      · exact b
    · intro b;exact ⟨Or.inr b,fun a=>disjoint_left.mp dis a b⟩
  have cut : ∀ F,insideCost A z U ≤ insideCost A z F := by
    intro F
    change energy A (shore (shore w Y) U)+energy A (shore (shore w Y) Uᶜ)≤
      energy A (shore (shore w Y) F)+energy A (shore (shore w Y) Fᶜ)
    simp only [restricted_shore,left,right];exact minimal F
  have reverse : ∀ F,insideCost A z Uᶜ ≤ insideCost A z F := by
    intro F;simpa [insideCost,add_comm] using cut F
  have pay (F : Finset I) (bound : ∀ R,insideCost A z F ≤ insideCost A z R) (i : I) :
      0≤shore z Fᶜ i*(row A (shore z F) i-row A (shore z Fᶜ) i) := by
    by_cases excluded : i∈F
    · simp [shore,excluded]
    have eq : shore z Fᶜ i=z i := by simp [shore,excluded]
    rw [eq]
    rcases (shore_nonneg hw Y i).eq_or_lt with zero|positive
    · change 0=z i at zero;rw [←zero,zero_mul]
    · have h := mincut_crossing tf.symmetry (tf.diagonal i) excluded positive bound
      have r : row A z i=row A (shore z F) i+row A (shore z Fᶜ) i := by
        conv_lhs => rw [←shore_decomposition z F]
        simp only [R3Spectral.row,mul_add,sum_add_distrib]
      exact mul_nonneg positive.le (by linarith only [r,h])
  refine ⟨U,V,un,dis,small,fun m m0=>mul_nonneg m0 (by linarith only [cost]),?_⟩
  intro K hk
  have posU i := pay Uᶜ reverse i
  have posV i := pay U cut i
  simp only [compl_compl,z,restricted_shore,left,right] at posU posV
  exact ⟨sum_nonneg (fun i _=>mul_nonneg (hk i) (posU i)),sum_nonneg (fun i _=>mul_nonneg (hk i) (posV i))⟩
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.restricted_shore
#print axioms SparseHalfSuite.ColoredCuts.secondary_local_rows
