import Main_ForestNeighbourPurchase
import Main_ReferenceSkew
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Two complementary physical halves at one root. The first charges the
remaining internal edges; the second charges both those edges and their price. -/
theorem convex_purchase_pair (A : M I) (tf : R4Sphere.TF A) (X ν : V I)
    (x0 : ∀ i,0≤X i) (law : capacities ν) {y T : ℝ} (yp : 1/2<y)
    (mass : ∑ i,X i=1-y) (t0 : 0<T) (bad : T≤beta A (fun i=>X i+y*ν i)) (b : I) :
    let a := 1-row A ν b
    let q := 1-1/(2*y)
    let B := T/y^2
    let s := (energy A ν-B)/q
    let J := energy A (fun i=>ν i-neighborMass A ν b i)
    let F := J/a
    let z := form A (neighborMass A ν b) X/y
    q<a ∧ 0≤F ∧ F<s ∧ B≤(a-q)*(s-F) ∧
      (T-energy A X)/y^2*a≤q^2*F+q*(form A ν X/y-z) := by
  intro a q B s J F z
  have y0 : 0<y := by linarith
  have q0 : 0<q := sub_pos.mpr ((div_lt_one (show 0<2*y by linarith)).mpr (by linarith))
  have b0 : 0<B := div_pos t0 (sq_pos_of_pos y0)
  have room : q<a := by
    have := neighbourhood_mass_cap A tf X ν x0 law y0 mass t0 bad b
    dsimp only [q,a];linarith
  have ap := q0.trans room
  have sf : s*q=energy A ν-B := div_mul_cancel₀ _ q0.ne'
  have fj : F*a=J := div_mul_cancel₀ _ ap.ne'
  have non i : 0≤ν i-neighborMass A ν b i := by
    rcases tf.entries b i with z|z <;> simp [neighborMass,z,law.1 i]
  have j0 : 0≤J := div_nonneg (sum_nonneg (fun i _=>mul_nonneg (non i) (sum_nonneg
    (fun j _=>mul_nonneg (by rcases tf.entries i j with z|z <;> simp [z]) (non j))))) (by norm_num)
  let c := q/a
  have ca : c*a=q := div_mul_cancel₀ _ ap.ne'
  have cj : c*J=q*F := by rw [←fj,←ca];ring
  have sk := residual_removal A tf X ν x0 law yp mass bad b room.le
  change s*(2*row A ν b-1)≤s-2*energy A ν-2*(1-c)*J at sk
  have da : row A ν b=1-a := by dsimp [a];ring
  rw [da] at sk
  have cost : B≤(a-q)*(s-F) := by nlinarith only [sf,cj,fj,sk]
  have small : F<s := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr room.le) (sub_nonpos.mpr h))) (b0.trans_le cost)
  refine ⟨room,div_nonneg j0 ap.le,small,cost,?_⟩
  have c0 : 0≤c := div_nonneg q0.le ap.le
  have c1 : c≤1 := (div_le_one ap).mpr room.le
  have test := paired_profiles A tf X ν x0 law y0 mass bad b 1 (1-c) zero_le_one le_rfl (by linarith) (by linarith)
  have bill := (test (by change 1*row A ν b+(1-c)*a=1/(2*y);rw [da];dsimp only [q] at ca;linarith only [ca])).2
  have split := (residual_energy A tf ν b).1
  change J=energy A ν-form A (neighborMass A ν b) ν at split
  have pay : (T-energy A X)/y^2≤c^2*J+c*(form A ν X/y-z) := by
    simpa [split,z,exteriorBill,priceBill] using bill
  have clear : (c^2*J+c*(form A ν X/y-z))*a=q^2*F+q*(form A ν X/y-z) := by
    calc _ = (c*J)*(c*a)+(c*a)*(form A ν X/y-z) := by ring
         _ = _ := by rw [cj,ca];ring
  exact (mul_le_mul_of_nonneg_right pay ap.le).trans_eq clear
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.convex_purchase_pair
