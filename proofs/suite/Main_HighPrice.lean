import Main_SiteMoments
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem high_price_budget (A : M I) (tf : R4Sphere.TF A) (X ν : V I)
    (x0 : ∀ i,0≤X i) (law : capacities ν) {x : ℝ} (mass : ∑ i,X i=x) (xp : 0<x) :
    (∑ i,ν i*(if 1/2<row A X i/x then row A ν i else 0))≤energy A ν := by
  classical
  let H := univ.filter (fun i=>1/2<row A X i/x)
  let a := shore ν H
  let b := shore ν Hᶜ
  have high {i} (mem : i∈H) := (lt_div_iff₀ xp).mp (mem_filter.mp mem).2
  have stable {i j} (hi : i∈H) (hj : j∈H) : A i j=0 := by
    apply (tf.entries i j).resolve_right
    intro edge
    have bill := sum_le_sum (s:=univ) (fun u _=>mul_le_mul_of_nonneg_right (neighbors_disjoint A tf edge u) (x0 u))
    simp only [add_mul,sum_add_distrib,one_mul,mass] at bill
    change row A X i+row A X j≤x at bill
    linarith only [high hi,high hj,bill]
  have zero : energy A a=0 := by
    unfold energy R4Rounding.cost form row
    have term i j : a i*(A i j*a j)=0 := by
      by_cases hi : i∈H <;> by_cases hj : j∈H <;> simp [a,shore,hi,hj,fun (h : i∈H) (k : j∈H)=>stable h k]
    simp only [mul_sum,term,sum_const_zero,zero_div]
  have restore : (fun i=>1*a i+1*b i)=ν := by simpa only [one_mul,a,b] using shore_decomposition ν H
  have bill := R4Rounding.splitCost A tf.symmetry a b 1 1
  change energy A (fun i=>1*a i+1*b i)=1^2*energy A a+1^2*energy A b+1*1*form A a b at bill
  rw [restore,zero] at bill
  have cross := form_add_right A a a b 1 1
  rw [restore] at cross
  have nonneg : 0≤energy A b := by
    unfold energy R4Rounding.cost form row
    have b0 := shore_nonneg law Hᶜ
    exact div_nonneg (sum_nonneg (fun i _=>mul_nonneg (b0 i) (sum_nonneg (fun j _=>mul_nonneg
      (by rcases tf.entries i j with v|v <;> simp [v]) (b0 j))))) (by norm_num)
  have starting : (∑ i,ν i*(if 1/2<row A X i/x then row A ν i else 0))=form A a ν := by
    apply sum_congr rfl;intro i _
    by_cases h : 1/2<row A X i/x <;> simp [a,shore,H,h]
  change form A a a/2=0 at zero
  rw [starting];linarith only [nonneg,zero,bill,cross]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.high_price_budget
