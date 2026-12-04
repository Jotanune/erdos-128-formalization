import Main_DensityMatching
open Finset
namespace SparseHalfSuite.DensityWindow
noncomputable section
abbrev Label := Fin 12
abbrev Orders := Equiv.Perm Label
def mean (f : Orders→ℝ) := (∑ σ,f σ)/(Fintype.card Orders:ℝ)

theorem mean_const (c : ℝ) : mean (fun _=>c)=c := by
  have pos : 0<(Fintype.card Orders:ℝ):=by exact_mod_cast Fintype.card_pos
  simp [mean,pos.ne']

theorem mean_sum {I : Type} [Fintype I] (f : I→Orders→ℝ) :
    mean (fun σ=>∑ i,f i σ)=∑ i,mean (f i) := by
  unfold mean; rw [sum_comm];simp only [div_eq_mul_inv,sum_mul]

theorem mean_mul (c : ℝ) (f : Orders→ℝ) : mean (fun σ=>c*f σ)=c*mean f := by
  unfold mean;rw [←mul_sum];ring

theorem mean_sub (f g : Orders→ℝ) : mean (fun σ=>f σ-g σ)=mean f-mean g := by
  unfold mean;rw [sum_sub_distrib,sub_div]

theorem perm_mean (f : Orders→ℝ) (τ : Orders) : mean (fun σ=>f (σ*τ))=mean f := by
  unfold mean;rw [show (∑ σ : Orders,f (σ*τ))=∑ σ : Orders,f σ from Equiv.sum_comp (Equiv.mulRight τ) f]

theorem inclusion_mean (f : Label→ℝ) (i : Label) :
    mean (fun σ=>f (σ i))=(∑ j,f j)/12 := by
  classical
  have eq (j : Label) : mean (fun σ=>f (σ j))=mean (fun σ=>f (σ i)) := by
    have d:=perm_mean (fun σ=>f (σ i)) (Equiv.swap i j)
    simpa [Equiv.Perm.mul_apply] using d
  have row (σ : Orders) : (∑ j,f (σ j))=∑ j,f j:=Equiv.sum_comp σ f
  have s:=mean_sum (fun j σ=>f (σ j))
  simp_rw [row] at s
  rw [mean_const] at s
  simp_rw [eq] at s
  simp at s
  linarith

theorem inclusion_pair (f : Label→ℝ) (i j : Label) (ij : i≠j) :
    mean (fun σ=>f (σ i)*f (σ j))=
      (((∑ q,f q)^2)-(∑ q,(f q)^2))/(12*11) := by
  classical
  have same (k : Label) (ki : k≠i) :
      mean (fun σ=>f (σ i)*f (σ k))=mean (fun σ=>f (σ i)*f (σ j)) := by
    have d:=perm_mean (fun σ=>f (σ i)*f (σ j)) (Equiv.swap j k)
    simpa [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne ij ki.symm] using d
  let pair (k : Label):=mean (fun σ=>f (σ i)*f (σ k))
  have off : ∑ k ∈ univ.erase i,pair k=11*pair j := by
    calc
      _ = ∑ _k ∈ (univ:Finset Label).erase i,pair j:=sum_congr rfl fun k hk=>same k (ne_of_mem_erase hk)
      _ = _ := by simp
  have row (σ : Orders) : (∑ k,f (σ i)*f (σ k))=(∑ k,f k)*f (σ i) := by
    rw [←mul_sum,Equiv.sum_comp σ f,mul_comm]
  have s:=mean_sum (fun k σ=>f (σ i)*f (σ k))
  simp_rw [row] at s
  rw [mean_mul,inclusion_mean] at s
  change _=∑ k,pair k at s
  rw [←add_sum_erase univ pair (mem_univ i),off] at s
  have diag : pair i=(∑ k,(f k)^2)/12 := by
    simpa [pair,pow_two] using (inclusion_mean (fun q=>f q*f q) i)
  rw [diag] at s
  change pair j=_
  nlinarith only [s]

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.mean_const
#print axioms SparseHalfSuite.DensityWindow.mean_sum
#print axioms SparseHalfSuite.DensityWindow.mean_mul
#print axioms SparseHalfSuite.DensityWindow.mean_sub
#print axioms SparseHalfSuite.DensityWindow.perm_mean
#print axioms SparseHalfSuite.DensityWindow.inclusion_mean
#print axioms SparseHalfSuite.DensityWindow.inclusion_pair
