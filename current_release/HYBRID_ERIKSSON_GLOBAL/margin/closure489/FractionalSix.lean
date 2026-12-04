import RootedCutSquare
import Main_FractionalCut
open Finset R3Spectral HybridFiniteLift SparseHalfSuite SparseHalfSuite.Cuts
namespace FractionalSix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def side (w g : V ι) (i : ι) : ℝ := ((1+g i)/2)*w i

omit [DecidableEq ι] in
theorem side_cap (w g : V ι) (hw : capacities w) (hg : ∀ i,-1≤g i ∧ g i≤1) (i : ι) :
    0 ≤ side w g i ∧ side w g i ≤ w i := by
  obtain ⟨hl,hu⟩:=hg i
  constructor
  · exact mul_nonneg (by linarith) (hw.1 i)
  · exact (mul_le_mul_of_nonneg_right (by linarith : (1+g i)/2≤1) (hw.1 i)).trans_eq (one_mul _)

theorem signed_bill (A : M ι) (sy : symm A) (w g : V ι) :
    (form A w w+form A (fun i=>g i*w i) (fun i=>g i*w i))/4 = splitBill A w (side w g) := by
  let s := side w g
  let t := fun i=>w i-s i
  have hp : (fun i=>s i+t i)=w := by funext i; dsimp [t]; ring
  have hm : (fun i=>s i-t i)=(fun i=>g i*w i) := by funext i; dsimp [s,t,side]; ring
  have H:=HybridHC.signedEnergy A sy s t
  rw [hp,hm] at H
  exact H

theorem pointwise_minimum (A : M ι) (sy : symm A) (diag : ∀ i,A i i=0)
    (w : V ι) (hw : capacities w) (I : ℝ) (floor : ∀ S,I ≤ insideCost A w S)
    (g : V ι) (hg : ∀ i,-1≤g i ∧ g i≤1) :
    0 ≤ splitBill A w (side w g)-I := by
  obtain ⟨S,h⟩:=round_fractional_cut A sy diag w (side w g) (side_cap w g hw hg)
  exact sub_nonneg.mpr ((floor S).trans h)

theorem pointwise_purchase (A : M ι) (sy : symm A) (w g : V ι) (hw : capacities w)
    (hg : ∀ i,-1≤g i ∧ g i≤1)
    (ell b cap : ℝ) (ep : 0<ell) (bad : b≤beta A w)
    (density : energy A w≤cap/2) (risk : 0≤cap/2-4*b) :
    0≤splitBill A w (side w g) + ((cap/2-4*b)*ell/2-2*b)
      + ((cap/2-4*b)/(2*ell)-2*b)*(∑ i,g i*w i)^2 := by
  let s:=side w g
  let t:=fun i=>w i-s i
  have aux : ∀ i,s i-t i=g i*w i := by intro i; dsimp [s,t,side]; ring
  have z : (∑ i,s i) - (∑ i,t i) = ∑ i,g i*w i := by
    rw [←sum_sub_distrib]; exact sum_congr rfl fun i _=>aux i
  have H:=HybridHC.arbitrary A sy w s t hw (by funext i; dsimp [t]; ring)
      (fun i=>(side_cap w g hw hg i).1) (fun i=>sub_nonneg.mpr (side_cap w g hw hg i).2)
      ell b cap ep bad density risk
  rw [z] at H
  exact H

omit [DecidableEq ι] in
theorem six_roots (w : V ι) (hw : capacities w) (mark : (Fin 6→ι)→Bool)
    (price : (Fin 6→ι)→ℝ) (valid : ∀ r,0≤price r) :
    0≤expectation (Fin 6) w (fun r=>if mark r then price r else 0) := by
  apply sum_nonneg
  intro r _
  apply mul_nonneg (sampleWeight_nonneg hw.1 r)
  by_cases hm : mark r = true
  · simpa only [hm,if_true] using valid r
  · simp [hm]

theorem interior_gain (A L z q : ℝ) (hA : 0≤A) (hz : A*z = -L) :
    A*z^2+2*L*z ≤ A*q^2+2*L*q := by
  have v:=mul_nonneg hA (sq_nonneg (q-z))
  nlinarith only [v,congrArg (fun x : ℝ=>x*q) hz,congrArg (fun x : ℝ=>x*z) hz]
end
end FractionalSix
#print axioms FractionalSix.signed_bill
#print axioms FractionalSix.pointwise_minimum
#print axioms FractionalSix.pointwise_purchase
#print axioms FractionalSix.six_roots
#print axioms FractionalSix.interior_gain
