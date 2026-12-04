import Main_DensityPurchasesCovariance
import Main_DensityPurchasesOccupancy
import Main_DensityFusionLimit
open Finset R3Spectral
namespace SparseHalfSuite.DensityWindow
open Cuts CubicLaw
noncomputable section
variable {I : Type} [Fintype I]

def orderWeights (_ : Orders) : ℝ := 1/(Fintype.card Orders:ℝ)
theorem order_law : capacities orderWeights := by
  have pos : 0<(Fintype.card Orders:ℝ):=by exact_mod_cast Fintype.card_pos
  refine ⟨fun _=>by unfold orderWeights;positivity,?_⟩
  simp [orderWeights,pos.ne']

theorem order_expect (f : Orders→ℝ) : average orderWeights f=mean f := by
  change (∑ s,(1/(Fintype.card Orders:ℝ))*f s)=(∑ s,f s)/(Fintype.card Orders:ℝ)
  rw [←mul_sum];ring

theorem residual_quota (A : M I) (tf : R4Sphere.TF A) (a : V I) (law : capacities a)
    {p : ℝ} (p0 : 0≤p) (p1 : p≤1) :
    ∃ v : ℝ, 0≤v ∧ p*(1-p)-1/48≤v ∧
      QuotaBound A a p (p^2*energy A a-(v/11)*max 0 (energy A a-1/30)) := by
  classical
  obtain ⟨z,bb,mass,loss⟩:=occupancy p0 p1
  let v : ℝ := (∑ i,z i^2)/12-p^2
  obtain ⟨v0,vlow⟩:=variance_bound mass loss
  refine ⟨v,v0,vlow,?_⟩
  by_cases small : energy A a≤1/30
  · rw [max_eq_left (sub_nonpos.mpr small),mul_zero,sub_zero]
    exact proportional_quota A a law p0 p1
  rw [max_eq_right (by linarith : 0≤energy A a-1/30)]
  obtain ⟨g,nn,gt,gm,gcost⟩:=twelfth_parts A tf a law
  let pick (σ : Orders) := blend (fun j=>z (σ j)) g
  have weight (σ : Orders) : (∑ j,z (σ j))=12*p := (Equiv.sum_comp σ z).trans mass
  have pickmass σ : (∑ i,pick σ i)=p := by
    change (∑ i,∑ j,z (σ j)*g j i)=p
    rw [sum_comm];simp_rw [←mul_sum,gm];rw [←sum_mul,weight];norm_num;ring
  have center i : mean (fun σ=>pick σ i)=p*a i := by
    change mean (fun σ=>∑ j,z (σ j)*g j i)=p*a i
    simp_rw [mul_comm _ (g _ i),mean_sum,mean_mul,inclusion_mean,mass]
    rw [←sum_mul,gt];ring
  have pack : CenteredQuota a p orderWeights pick := by
    refine ⟨order_law,fun σ _=>⟨fun i=>⟨sum_nonneg (fun j _=>mul_nonneg (bb (σ j)).1 (nn j i)),?_⟩,pickmass σ⟩,
      fun i=>(order_expect _).trans (center i)⟩
    change (∑ j,z (σ j)*g j i)≤a i
    exact (sum_le_sum (fun j _=>mul_le_of_le_one_left (nn j i) (bb (σ j)).2)).trans_eq (gt i)
  refine ⟨Orders,inferInstance,orderWeights,pick,pack,?_⟩
  rw [order_expect]
  have mat:=mean_cost A tf.symmetry g z mass (show (∑ i,z i^2)/12=p^2+v by dsimp [v];ring)
  have rg : (fun i=>∑ j,g j i)=a :=funext gt
  rw [rg] at mat
  change mean (fun σ=>energy A (blend (fun j=>z (σ j)) g))≤_
  rw [mat]
  nlinarith only [mul_le_mul_of_nonneg_left gcost (by positivity : 0≤12*v/11)]

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.order_law
#print axioms SparseHalfSuite.DensityWindow.order_expect
#print axioms SparseHalfSuite.DensityWindow.residual_quota
