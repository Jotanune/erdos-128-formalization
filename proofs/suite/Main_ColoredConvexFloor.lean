import Main_ConvexCut
import Main_ForestNeighbourGuard
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem single_price_floor (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (xn : ∀ i,0≤X i)
    (law : capacities ν) {y T D : ℝ} (yp : 1/2<y) (mass : ∑ i,X i=1-y) (tp : 0<T)
    (bad : T≤beta A (fun i=>X i+y*ν i)) (dn : 0≤D) (cap : ∀ i,0<ν i → row A ν i≤D) (b : I) :
    let q:=1-1/(2*y)
    let e:=energy A (fun j=>ν j-neighborMass A ν b j)
    let a:=1-row A ν b
    let δ:=((T-energy A X)/y^2)/q-form A ν X/y
    max 0 (min (energy A ν-D*q) (δ/q))≤e/a := by
  intro q e a δ
  obtain ⟨room,non,_,_,_⟩:=convex_purchase_pair A tf X ν xn law yp mass tp bad b
  have qp : 0<q:=sub_pos.mpr ((div_lt_one (show 0<2*y by linarith)).mpr (by linarith))
  have ap : 0<a:=qp.trans room
  have row0 : 0≤row A ν b:=sum_nonneg fun j _=>mul_nonneg (by rcases tf.entries b j with h|h <;> simp [h]) (law.1 j)
  apply max_le non
  by_cases large : q≤row A ν b
  · apply (min_le_right _ _).trans
    have pay:=neighbourhood_pair_purchase A tf X ν xn law yp mass tp bad b large
    change ((T-energy A X)/y^2)/q≤form A ν X/y+q*(e/a) at pay
    apply (div_le_iff₀ qp).mpr;dsimp only [δ];linarith only [pay]
  · apply (min_le_left _ _).trans
    have cost : e=energy A ν-form A (neighborMass A ν b) ν:=(residual_energy A tf ν b).1
    have bill : form A (neighborMass A ν b) ν≤D*row A ν b:=by
      change (∑ i,neighborMass A ν b i*row A ν i)≤D*∑ i,neighborMass A ν b i
      rw [mul_sum];apply sum_le_sum;intro i _
      have ni : 0≤neighborMass A ν b i:=mul_nonneg (by rcases tf.entries b i with h|h <;> simp [h]) (law.1 i)
      rcases (law.1 i).eq_or_lt with z|pos
      · simp [neighborMass,←z]
      · simpa only [mul_comm D] using mul_le_mul_of_nonneg_left (cap i pos) ni
    have en : 0≤e:=by rw [←div_mul_cancel₀ e ap.ne'];exact mul_nonneg non ap.le
    have cheap : e≤e/a:=by
      apply (le_div_iff₀ ap).mpr
      exact mul_le_of_le_one_right en (show a≤1 by dsimp only [a];linarith only [row0])
    linarith only [cost,bill,cheap,mul_le_mul_of_nonneg_left (le_of_not_ge large) dn]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.single_price_floor
