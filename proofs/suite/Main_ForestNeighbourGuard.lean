import Main_ForestNeighbourPurchase
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- At the root selected by residual energy per unit of unoccupied mass, either the
degree moment leaves enough mass for the first alternative, or the two complementary
small purchases bound the price gap. Both conclusions use the same physical cut. -/
theorem neighbourhood_guard (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (x0 : ∀ i,0≤X i)
    (law : capacities ν) {x y T D : ℝ} (xp : 0<x) (yp : 1/2<y) (mx : ∑ i,X i=x)
    (total : x+y=1) (t0 : 0<T) (bad : T≤beta A (fun i=>X i+y*ν i)) (D0 : 0≤D)
    (bound : ∀ i,0<ν i → row A ν i≤D) :
    let π i := X i/x
    let d := row A ν
    let q := 1-1/(2*y)
    let L := average π d
    let J := average ν (fun i=>d i*(1/2-row A X i/x))
    let price := ((T-energy A X)/y^2)/q
    0<1-L ∧ (energy A ν-q*D≤J/(1-L) ∨ price-form A ν X/y≤q*(J/(1-L))) := by
  intro π d q L J price
  have y0 : 0<y := by linarith
  have p1 : 1/(2*y)<1 := (div_lt_one (show 0<2*y by linarith)).mpr (by linarith)
  have q0 : 0<q := by dsimp [q];linarith
  have prob : capacities π := ⟨fun i=>div_nonneg (x0 i) xp.le,by
    simp only [π,div_eq_mul_inv,←sum_mul,mx,mul_inv_cancel₀ xp.ne']⟩
  let m i := 1-d i
  let costs i := energy A (fun j=>ν j-neighborMass A ν i j)
  have rem i : 0<m i := sub_pos.mpr ((neighbourhood_mass_cap A tf X ν x0 law y0 (by linarith only [mx,total]) t0 bad i).trans p1)
  have non i : 0≤d i := sum_nonneg (fun j _=>mul_nonneg
    (by rcases tf.entries i j with z|z <;> simp [z]) (law.1 j))
  have costs0 i : 0≤costs i := by
    let f j := ν j-neighborMass A ν i j
    have pos j : 0≤f j := by rcases tf.entries i j with z|z <;> simp [f,neighborMass,z,law.1 j]
    exact div_nonneg (sum_nonneg (fun k _=>mul_nonneg (pos k) (sum_nonneg (fun j _=>mul_nonneg
      (by rcases tf.entries k j with z|z <;> simp [z]) (pos j))))) (by norm_num)
  have mj : average π costs=J := by
    have e : costs=residual A ν d (average ν d) := funext (fun i=>uncovered_energy A tf ν i)
    rw [e];exact mean_uncovered A tf.symmetry X ν xp mx
  have mm : average π m=1-L := by
    change (∑ i,π i*(1-d i))=1-∑ i,π i*d i
    simp only [mul_sub,mul_one,sum_sub_distrib,prob.2]
  have wet : L≤1/(2*y) := average_cap π prob d _ (fun i _=>(neighbourhood_mass_cap A tf X ν x0 law y0 (by linarith only [mx,total]) t0 bad i).le)
  have mp : 0<1-L := by linarith
  obtain ⟨b,_,positive,ratio⟩ := select_residual_ratio π costs m prob costs0 (fun i=>(rem i).le) (mm ▸ mp)
  rw [mj,mm] at ratio
  refine ⟨mp,?_⟩
  by_cases large : q≤d b
  · right
    have pay := neighbourhood_pair_purchase A tf X ν x0 law yp (by linarith only [mx,total]) t0 bad b large
    change price≤form A ν X/y+q*(costs b/m b) at pay
    linarith only [pay,mul_le_mul_of_nonneg_left ratio q0.le]
  · left
    have ceiling : form A (neighborMass A ν b) ν≤D*d b := by
      change (∑ i,neighborMass A ν b i*d i)≤D*∑ i,neighborMass A ν b i
      rw [mul_sum];apply sum_le_sum;intro i _
      have ni : 0≤neighborMass A ν b i := mul_nonneg (by rcases tf.entries b i with z|z <;> simp [z]) (law.1 i)
      rcases (law.1 i).eq_or_lt with z|pos
      · simp [neighborMass,←z]
      · simpa only [mul_comm D] using mul_le_mul_of_nonneg_left (bound i pos) ni
    have eq := (residual_energy A tf ν b).1
    change costs b=energy A ν-form A (neighborMass A ν b) ν at eq
    have less : costs b≤costs b/m b := by
      apply (le_div_iff₀ positive).mpr
      exact mul_le_of_le_one_right (costs0 b) (show m b≤1 by dsimp [m];linarith only [non b])
    have high := mul_le_mul_of_nonneg_left (le_of_not_ge large) D0
    linarith only [ceiling,eq,less,ratio,high]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.neighbourhood_guard
