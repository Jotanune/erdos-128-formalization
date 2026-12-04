import Main_ForestDensity
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem supported_average {J : Type} [Fintype J] (a f : J→ℝ) (nn : ∀ i,0≤a i)
    (pos : 0<∑ i,a i) (t : ℝ) (budget : (∑ i,a i)*t≤∑ i,a i*f i) :
    ∃ i,0<a i ∧ t≤f i := by
  by_contra! h
  obtain ⟨k,hk⟩ : ∃ k,0<a k := by
    by_contra! nz;exact pos.not_ge (sum_nonpos fun k _=>nz k)
  have terms j : a j*f j≤a j*t := by
    rcases (nn j).eq_or_lt with z|p
    · simp [←z]
    · exact mul_le_mul_of_nonneg_left (h j p).le p.le
  have cmp := sum_lt_sum (s:=univ) (fun j _=>terms j)
    ⟨k,mem_univ _,mul_lt_mul_of_pos_left (h k hk) hk⟩
  rw [←sum_mul] at cmp;exact cmp.not_ge budget

theorem density_directions (A : M I) (tf : R4Sphere.TF A) (w : V I) (hw : capacities w)
    (pos : 0<2*energy A w) :
    (∃ i, row A w i≤2*energy A w) ∧
    ∃ i j,A i j=1 ∧ 2*(2*energy A w)≤row A w i+row A w j := by
  let d := row A w
  let ρ := ∑ i,w i*d i
  have density : 2*energy A w=ρ := by dsimp [energy,R4Rounding.cost,ρ,d,form];ring
  rw [density] at pos ⊢
  have low := supported_average w (fun i=>-d i) hw.1 (by rw [hw.2];norm_num) (-ρ)
    (by simp only [hw.2,one_mul,mul_neg,sum_neg_distrib];rfl)
  obtain ⟨v,_,hv⟩ := low
  refine ⟨⟨v,by change d v≤ρ;linarith⟩,?_⟩
  let a (p : I×I) := w p.1*(A p.1 p.2*w p.2)
  have mass : (∑ p,a p)=ρ := by simp [a,ρ,d,row,Fintype.sum_prod_type,←mul_sum]
  have nn i j : 0≤A i j := by rcases tf.entries i j with u|u <;> simp [u]
  have hnn p : 0≤a p := mul_nonneg (hw.1 _) (mul_nonneg (nn _ _) (hw.1 _))
  have squares := sum_nonneg (s:=univ) (fun i _=>mul_nonneg (hw.1 i) (sq_nonneg (d i-ρ)))
  have exp i : w i*(d i-ρ)^2=w i*(d i)^2-2*ρ*(w i*d i)+ρ^2*w i := by ring
  simp only [exp,sum_add_distrib,sum_sub_distrib,←mul_sum,hw.2,mul_one] at squares
  change 0≤(∑ i,w i*(d i)^2)-2*ρ*ρ+ρ^2 at squares
  have calc1 : (∑ p,a p*d p.1)=∑ i,w i*(d i)^2 := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl;intro i _
    change (∑ j,w i*(A i j*w j)*d i)=_
    rw [←sum_mul,←mul_sum];change w i*d i*d i=_;ring
  have calc2 : (∑ p,a p*d p.2)=∑ p,a p*d p.1 := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
    dsimp [a];rw [tf.symmetry j i];ring
  have b := supported_average a (fun p=>d p.1+d p.2) hnn (mass ▸ pos) (2*ρ) (by
    simp only [mul_add,sum_add_distrib,calc2,calc1,mass];nlinarith only [squares])
  obtain ⟨⟨i,j⟩,edge,bound⟩ := b
  refine ⟨i,j,(tf.entries i j).resolve_left (fun zero=>by simp [a,zero] at edge),?_⟩
  exact bound
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.supported_average
#print axioms SparseHalfSuite.Cuts.density_directions
