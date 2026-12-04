import Main_ConvexPurchases
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- Exchange the reference and the purchased site. The linear and quadratic
price terms use exactly the same price field W. -/
theorem reference_site_exchange (A : M I) (sy : symm A) (X ν g : V I) {x : ℝ} :
    let π i := X i/x
    let W j := row A X j/x
    average π (fun i=>average ν (fun j=>A i j*g j))=average ν (fun j=>W j*g j) := by
  intro π W
  rw [avg_swap]
  congr 1;funext j
  change (∑ i,(X i/x)*(A i j*g j))=((∑ i,A j i*X i)/x)*g j
  simp only [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl;intro i _;rw [sy i j];ring

theorem convex_purchase_averages (A : M I) (sy : symm A) (X ν : V I) {x y : ℝ}
    (xp : 0<x) (mx : ∑ i,X i=x) :
    let π i := X i/x
    let W i := row A X i/x
    let L := average ν W
    let h := x/y
    let a i := 1-row A ν i
    let z i := form A (neighborMass A ν i) X/y
    average π a=1-L ∧ form A ν X/y=h*L ∧ average π z=h*average ν (fun i=>(W i)^2) := by
  intro π W L h a z
  have pm : ∑ i,π i=1 := by simp only [π,div_eq_mul_inv,←sum_mul,mx,mul_inv_cancel₀ xp.ne']
  have lin := reference_site_exchange A sy X ν (fun _=>1) (x:=x)
  have roweq i : average ν (fun j=>A i j*(1:ℝ))=row A ν i := by
    change (∑ j,ν j*(A i j*1))=∑ j,A i j*ν j
    apply sum_congr rfl;intro j _;ring
  simp only [mul_one] at lin roweq
  simp_rw [roweq] at lin
  have res : average π a=1-L := by
    change (∑ i,π i*(1-row A ν i))=1-L
    simp only [mul_sub,mul_one,sum_sub_distrib,pm]
    change 1-average π (row A ν)=1-L;rw [lin]
  have hw j : row A X j=x*W j := by dsimp [W];field_simp
  have total : form A ν X/y=h*L := by
    change (∑ j,ν j*row A X j)/y=(x/y)*∑ j,ν j*W j
    simp_rw [hw, show ∀ j,ν j*(x*W j)=x*(ν j*W j) by intro j;ring]
    rw [←mul_sum];ring
  refine ⟨res,total,?_⟩
  have price i : z i=h*average ν (fun j=>A i j*W j) := by
    change (∑ j,(A i j*ν j)*row A X j)/y=(x/y)*∑ j,ν j*(A i j*W j)
    simp_rw [hw,show ∀ j,(A i j*ν j)*(x*W j)=x*(ν j*(A i j*W j)) by intro j;ring]
    rw [←mul_sum];ring
  change average π z=_
  rw [funext price,avg_scale,reference_site_exchange A sy X ν W]
  simp only [W,pow_two]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.reference_site_exchange
#print axioms SparseHalfSuite.Cuts.convex_purchase_averages
