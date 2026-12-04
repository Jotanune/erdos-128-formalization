import Main_DensityPurchasesPermutation
import Main_DensityPurchasesEnergy
open Finset R3Spectral
namespace SparseHalfSuite.DensityWindow
noncomputable section
variable {I : Type} [Fintype I]

theorem centered_pair (z : Label→ℝ) {p v : ℝ} (mass : (∑ i,z i)=12*p)
    (diag : (∑ i,z i^2)/12=p^2+v) (i j : Label) :
    mean (fun σ=>z (σ i)*z (σ j))=(p^2-v/11)+(if i=j then 12*v/11 else 0) := by
  by_cases same : i=j
  · subst j;rw [if_pos rfl]
    have eq:=inclusion_mean (fun q=>z q*z q) i
    change mean (fun σ=>z (σ i)*z (σ i))=(∑ j,z j*z j)/12 at eq
    simp_rw [←pow_two] at eq
    simpa only [←pow_two] using (eq.trans (by linarith only [diag] : (∑ j,z j^2)/12=p^2-v/11+12*v/11))
  · rw [if_neg same,inclusion_pair z i j same,mass];nlinarith only [diag]

theorem mean_cost (A : M I) (sy : symm A) (g : Label→V I) (z : Label→ℝ) {p v : ℝ}
    (mass : (∑ i,z i)=12*p) (diag : (∑ i,z i^2)/12=p^2+v) :
    mean (fun σ=>SparseHalfSuite.energy A (blend (fun j=>z (σ j)) g))=
      (p^2-v/11)*SparseHalfSuite.energy A (fun i=>∑ j,g j i)+
      (12*v/11)*(∑ j,SparseHalfSuite.energy A (g j)) := by
  classical
  let K (j k : Label):=form A (g j) (g k)/2
  have bil (σ : Orders) : SparseHalfSuite.energy A (blend (fun j=>z (σ j)) g)=
      ∑ j,∑ k,K j k*(z (σ j)*z (σ k)) := by
    rw [energy_blend A sy];exact sum_congr rfl fun j _=>sum_congr rfl fun k _=>mul_comm _ _
  have one (j k : Label) :
      mean (fun σ=>K j k*(z (σ j)*z (σ k)))=
      (p^2-v/11)*K j k+(if k=j then (12*v/11)*K j j else 0) := by
    rw [mean_mul,centered_pair z mass diag]
    by_cases h : j=k
    · subst k;simp;ring
    · simp [h,Ne.symm h];ring
  simp_rw [bil,mean_sum,one,sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,←mul_sum]
  have total:=energy_of_sum A sy g
  change _=(∑ j,∑ k,K j k) at total
  rw [←total]
  rfl

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.centered_pair
#print axioms SparseHalfSuite.DensityWindow.mean_cost
