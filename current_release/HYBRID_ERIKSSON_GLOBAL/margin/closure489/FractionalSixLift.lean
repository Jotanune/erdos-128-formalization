import FractionalSix
open Finset R3Spectral HybridFiniteLift SparseHalfSuite SparseHalfSuite.Cuts
namespace FractionalSix
noncomputable section
variable {ι : Type} [Fintype ι]

def pairPrice (A : M ι) (w g : V ι) (c k : ℝ) : ℝ :=
  ∑ i,∑ j,w i*w j*(A i j*(1+g i*g j)/4+c+k*g i*g j)

theorem contract_pair (A : M ι) (w g : V ι) (hw : capacities w) (c k : ℝ) :
    pairPrice A w g c k =
    (form A w w+form A (fun i=>g i*w i) (fun i=>g i*w i))/4+c+k*(∑ i,g i*w i)^2 := by
  have one : (∑ i,w i)*(∑ j,w j)=1 := by rw [hw.2]; ring
  calc
    _ = (1/4:ℝ)*form A w w+(1/4:ℝ)*form A (fun i=>g i*w i) (fun i=>g i*w i)
       +c*((∑ i,w i)*(∑ j,w j))+k*((∑ i,g i*w i)*(∑ j,g j*w j)) := by
      unfold pairPrice form row
      simp only [sum_mul_sum,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [one]; ring

variable [DecidableEq ι]

theorem eight_HC (A : M ι) (sy : symm A) (w : V ι) (hw : capacities w)
    (g : (Fin 6→ι)→V ι) (hg : ∀ r i, -1 ≤ g r i ∧ g r i ≤ 1) (mark : (Fin 6→ι)→Bool)
    (ell b cap : ℝ) (ep : 0<ell) (bad : b≤beta A w)
    (density : energy A w≤cap/2) (risk : 0≤cap/2-4*b) :
    0≤expectation (Fin 6) w (fun r=>if mark r then
      pairPrice A w (g r) ((cap/2-4*b)*ell/2-2*b) ((cap/2-4*b)/(2*ell)-2*b) else 0) := by
  apply six_roots w hw mark
  intro r
  rw [contract_pair A w (g r) hw,signed_bill A sy]
  exact pointwise_purchase A sy w (g r) hw (hg r) ell b cap ep bad density risk

theorem eight_MC (A : M ι) (sy : symm A) (diag : ∀ i,A i i=0)
    (w : V ι) (hw : capacities w) (I : ℝ) (floor : ∀ S,I ≤ insideCost A w S)
    (g : (Fin 6→ι)→V ι) (hg : ∀ r i, -1 ≤ g r i ∧ g r i ≤ 1) (mark : (Fin 6→ι)→Bool) :
    0≤expectation (Fin 6) w (fun r=>if mark r then pairPrice A w (g r) (-I) 0 else 0) := by
  apply six_roots w hw mark
  intro r
  rw [contract_pair A w (g r) hw,signed_bill A sy]
  simpa only [zero_mul,add_zero,sub_eq_add_neg] using pointwise_minimum A sy diag w hw I floor (g r) (hg r)
end
end FractionalSix
#print axioms FractionalSix.eight_MC
#print axioms FractionalSix.eight_HC
