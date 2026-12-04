import Main_ForestDensity
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Apply the small-density cut theorem inside the very shore used for the purchases.
All returned masses and energies use the original weights. -/
theorem secondary_minimum_cut (A : M I) (tf : R4Sphere.TF A) {w : V I}
    (hw : capacities w) (Y : Finset I) (yp : 0<value w Y)
    (low : 2*energy A (shore w Y)/(value w Y)^2<2486/10000)
    (bcl : DensityCut (Set.Iio (2486/10000)) (1/25)) :
    ∃ U V : Finset I, U∪V=Y ∧ Disjoint U V ∧ value w U≤value w V ∧
      energy A (shore w U)+energy A (shore w V)≤(value w Y)^2/25 ∧
      (∀ R,energy A (shore w U)+energy A (shore w V)≤energy A (shore w (Y∩R))+energy A (shore w (Y∩Rᶜ))) := by
  let y := value w Y
  have y0 : 0<y := yp
  let ν i := shore w Y i/y
  have my : (∑ i,shore w Y i)=y := by simp [y,shore,value]
  have law : capacities ν := ⟨fun i=>div_nonneg (shore_nonneg hw _ i) yp.le,by
    simp only [ν,div_eq_mul_inv,←sum_mul,my,mul_inv_cancel₀ y0.ne']⟩
  have orig : (fun i=>y*ν i)=shore w Y := by funext i;dsimp [ν];field_simp
  have price := R4Rounding.costScale A ν y
  rw [orig] at price
  change energy A (shore w Y)=y^2*energy A ν at price
  have inside : 2*energy A ν∈Set.Iio (2486/10000) := by
    change 2*energy A ν<2486/10000
    change 2*energy A (shore w Y)/y^2<_ at low
    rw [price,show 2*(y^2*energy A ν)/y^2=2*energy A ν by field_simp;ring] at low
    exact low
  obtain ⟨S,minimum,cost,small⟩ := minimum_from_split A tf law (real_density_cut A tf _ isOpen_Iio bcl ν law inside)
  have cut (B : Finset I) : shore w (Y∩B)=(fun i=>y*shore ν B i) := by
    funext i;by_cases yy : i∈Y <;> by_cases bb : i∈B <;> simp [shore,ν,yy,bb,y0.ne',mul_div_cancel₀]
  have mass (B : Finset I) : value w (Y∩B)=y*∑ i,shore ν B i := by
    have eq := congrArg (fun f : V I=>∑ i,f i) (cut B)
    change (∑ i,shore w (Y∩B) i)=∑ i,y*shore ν B i at eq
    rw [←mul_sum] at eq
    calc value w (Y∩B)=∑ i,shore w (Y∩B) i := by simp only [shore,sum_ite_mem,value,univ_inter]
         _=_ := eq
  have quota := congrArg (fun f : V I=>∑ i,f i) (shore_decomposition ν S)
  change (∑ i,(shore ν S i+shore ν Sᶜ i))=∑ i,ν i at quota
  rw [sum_add_distrib,law.2] at quota
  refine ⟨Y∩S,Y∩Sᶜ,?_,?_,?_,?_,?_⟩
  · ext i;by_cases h : i∈S <;> simp [h]
  · exact disjoint_left.mpr fun i a b=>(mem_compl.mp (mem_inter.mp b).2) (mem_inter.mp a).2
  · rw [mass,mass];exact mul_le_mul_of_nonneg_left (by linarith only [quota,small]) yp.le
  · rw [cut,cut]
    change R4Rounding.cost A _+R4Rounding.cost A _≤y^2/25
    rw [R4Rounding.costScale,R4Rounding.costScale,←mul_add]
    change energy A (shore ν S)+energy A (shore ν Sᶜ)≤1/25 at cost
    exact (mul_le_mul_of_nonneg_left cost (sq_nonneg y)).trans_eq (by ring)
  · intro R
    have bill (F : Finset I) : energy A (shore w (Y∩F))+energy A (shore w (Y∩Fᶜ))=y^2*insideCost A ν F := by
      rw [cut F,cut Fᶜ]
      unfold insideCost energy
      rw [R4Rounding.costScale,R4Rounding.costScale];ring
    rw [bill S,bill R];exact mul_le_mul_of_nonneg_left (minimum R) (sq_nonneg y)

theorem secondary_shore_cut (A : M I) (tf : R4Sphere.TF A) {w : V I}
    (hw : capacities w) (Y : Finset I) (yp : 0<value w Y)
    (low : 2*energy A (shore w Y)/(value w Y)^2<2486/10000)
    (bcl : DensityCut (Set.Iio (2486/10000)) (1/25)) :
    ∃ U V : Finset I, U∪V=Y ∧ Disjoint U V ∧ value w U≤value w V ∧
      energy A (shore w U)+energy A (shore w V)≤(value w Y)^2/25 := by
  obtain ⟨U,V,un,dis,small,cost,_⟩ := secondary_minimum_cut A tf hw Y yp low bcl
  exact ⟨U,V,un,dis,small,cost⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.secondary_shore_cut
#print axioms SparseHalfSuite.Cuts.secondary_minimum_cut
