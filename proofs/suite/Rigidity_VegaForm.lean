import Rigidity_VegaFrame
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Vega
noncomputable section
variable {K : Type} [Fintype K]

theorem cross_exchange (P Q : V (Fin 3)) :
    (∑ i,P i*((∑ j,Q j)-Q i))=∑ i,Q i*((∑ j,P j)-P i) := by
  simp only [Fin.sum_univ_three];ring

theorem profile_energy (A : M K) (zone : K→Fin 3) (u : V K) (P Q : V (Fin 3)) (x y : ℝ) :
    energy (matrix A zone) (profile u P Q x y)=energy A u+
      (∑ i,zonal zone u i*(P i+Q i))+(∑ i,P i*((∑ j,Q j)-Q i))+x*(∑ i,P i)+y*(∑ i,Q i)+x*y := by
  let G:=matrix A zone
  let f:=profile u P Q x y
  let Z:=zonal zone u
  change (∑ i,f i*row G f i)/2=_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two]
  simp only [f,G,profile,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  change ((∑ k,u k*row G f (.inl k))+((∑ i,P i*row G f (.inr (.inl i)))+
    ((∑ i,Q i*row G f (.inr (.inr (.inl i))))+(x*row G f (.inr (.inr (.inr 0)))+y*row G f (.inr (.inr (.inr 1)))))))/2=_
  have core (k : K) :=row_core A zone u P Q x y k
  have pos (i : Fin 3) :=(row_outer A zone u P Q x y i).1
  have neg (i : Fin 3) :=(row_outer A zone u P Q x y i).2
  obtain ⟨px,py⟩:=row_centres A zone u P Q x y
  simp_rw [show G=matrix A zone from rfl,show f=profile u P Q x y from rfl,core,pos,neg,px,py]
  have lift : (∑ k,u k*(row A u k+P (zone k)+Q (zone k)))=
      form A u u+∑ i,Z i*(P i+Q i) := by
    rw [show (∑ i,Z i*(P i+Q i))=_ from zone_integral zone u (fun i=>P i+Q i)]
    unfold form;simp_rw [mul_add,sum_add_distrib];ring
  rw [lift]
  change _=form A u u/2+_+_+_+_+_
  simp only [Fin.sum_univ_three,Z];ring

theorem profile_half {u f : V K} {P Q L R : V (Fin 3)} {x y a b : ℝ}
    (cores : ∀ k,0≤f k ∧ f k≤u k) (p : ∀ k,0≤L k ∧ L k≤P k) (q : ∀ k,0≤R k ∧ R k≤Q k)
    (cx : 0≤a ∧ a≤x) (cy : 0≤b ∧ b≤y)
    (quota : (∑ k,f k)+(∑ i,L i)+(∑ i,R i)+a+b=1/2) :
    profile f L R a b ∈ halves (profile u P Q x y) := by
  refine ⟨?_,(profile_mass _ _ _ _ _).trans quota⟩
  rintro (k|i|i|c)
  · exact cores k
  · exact p i
  · exact q i
  · fin_cases c
    · exact cx
    · exact cy

theorem profile_capacity {u : V K} {P Q : V (Fin 3)} {x y : ℝ}
    (cores : ∀ k,0≤u k) (p : ∀ i,0≤P i) (q : ∀ i,0≤Q i) (cx : 0≤x) (cy : 0≤y)
    (total : (∑ k,u k)+(∑ i,P i)+(∑ i,Q i)+x+y=1) :
    capacities (profile u P Q x y) := by
  refine ⟨?_,(profile_mass _ _ _ _ _).trans total⟩
  rintro (k|i|i|c)
  · exact cores k
  · exact p i
  · exact q i
  · fin_cases c
    · exact cx
    · exact cy
end
end SparseHalfSuite.Graphon.Vega
#print axioms SparseHalfSuite.Graphon.Vega.cross_exchange
#print axioms SparseHalfSuite.Graphon.Vega.profile_energy
#print axioms SparseHalfSuite.Graphon.Vega.profile_half
#print axioms SparseHalfSuite.Graphon.Vega.profile_capacity
