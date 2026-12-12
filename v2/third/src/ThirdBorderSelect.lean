import ThirdBorderPrice
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Border
open Vega
noncomputable section
variable {K : Type} [Fintype K] {A : M K} {zone : K→Fin 3}
variable {u : V K} {P Q : V (Fin 3)}
variable {a b c d x y s m r : ℝ}


theorem pivot {A B C D : ℝ} (ux : 0≤x) (uy : 0≤y)
    (pa : 0<A) (ca : A<a) (qb : 0≤B ∧ B≤b) (qc : 0≤C ∧ C≤c)
    (pd : 0<D) (cd : D<d) (total : A+B+C+D=m) (bill : edgeCost A B C D 0 0 ≤ 1/50) :
    Selection a b c d x y m := by
  let t:=min (min A (a-A)) (min D (d-D))
  have pt : 0<t:=lt_min (lt_min pa (sub_pos.mpr ca)) (lt_min pd (sub_pos.mpr cd))
  have a₀ : t≤A:=(min_le_left _ _).trans (min_le_left _ _)
  have a₁ : t≤a-A:=(min_le_left _ _).trans (min_le_right _ _)
  have d₀ : t≤D:=(min_le_right _ _).trans (min_le_left _ _)
  have d₁ : t≤d-D:=(min_le_right _ _).trans (min_le_right _ _)
  by_cases first : edgeCost (A+t) B C (D-t) 0 0 < 1/50
  · exact ⟨A+t,B,C,D-t,0,0,⟨by linarith,by linarith⟩,qb,qc,
      ⟨by linarith,by linarith⟩,⟨le_rfl,ux⟩,⟨le_rfl,uy⟩,by linarith,first⟩
  refine ⟨A-t,B,C,D+t,0,0,⟨by linarith,by linarith⟩,qb,qc,
    ⟨by linarith,by linarith⟩,⟨le_rfl,ux⟩,⟨le_rfl,uy⟩,by linarith,?_⟩
  dsimp [edgeCost] at first bill ⊢
  linarith only [first,bill,sq_pos_of_pos pt]

theorem partial_selection (good : Test r s a b c d) (ns : 0≤s)
    (diff : |a+d-(b+c)|≤s)
    (pa : 0<a) (pb : 0<b) (pc : 0<c) (pd : 0<d) (ux : 0≤x) (uy : 0≤y)
    (pm : 0<1/2-r) (fit : 1/2-r<a+b+c+d) :
    Selection a b c d x y (1/2-r) := by
  let t:=(1/2-r)/(a+b+c+d)
  have den : 0<a+b+c+d:=pm.trans fit
  have pos : 0<t:=div_pos pm den
  have bound : t<1:=(div_lt_one den).mpr fit
  have take (v : ℝ) (hv : 0<v) : 0<t*v ∧ t*v<v :=
    ⟨mul_pos pos hv,mul_lt_of_lt_one_left hv bound⟩
  have total : t*a+t*b+t*c+t*d=1/2-r := by
    rw [←mul_add,←mul_add,←mul_add]
    exact div_mul_cancel₀ _ den.ne'
  have test : Test r s (t*a) (t*b) (t*c) (t*d) := by
    rcases good with ⟨mass,small,paired⟩|h
    · refine Or.inl ⟨mass,small,?_⟩
      rw [←mul_sub,←mul_sub,mul_mul_mul_comm]
      exact mul_nonneg (mul_nonneg pos.le pos.le) paired
    · exact Or.inr h
  have delta : |t*a+t*d-(t*b+t*c)|≤s := by
    rw [←mul_add,←mul_add,←mul_sub,abs_mul,abs_of_pos pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) bound.le).trans diff
  exact pivot ux uy (take _ pa).1 (take _ pa).2 ⟨(take _ pb).1.le,(take _ pb).2.le⟩
    ⟨(take _ pc).1.le,(take _ pc).2.le⟩ (take _ pd).1 (take _ pd).2 total
    (fractional_price test ns delta total (total.symm ▸ pm.le))

theorem selection (good : Test r s a b c d) (ns : 0≤s)
    (sum : a+b+c+d=2/3-2*r-s) (diff : |a+d-(b+c)|≤s)
    (pa : 0<a) (pb : 0<b) (pc : 0<c) (pd : 0<d) (ux : 0≤x) (uy : 0≤y)
    (enough : 1/2-r≤a+b+c+d+x+y) :
    Selection a b c d x y (1/2-r) := by
  by_cases fit : 1/2-r<a+b+c+d
  · exact partial_selection good ns diff pa pb pc pd ux uy (by linarith) fit
  let t:=1/2-r-(a+b+c+d)
  have nt : 0≤t:=sub_nonneg.mpr (le_of_not_gt fit)
  have pick : ∃ X Y, (0≤X ∧ X≤x) ∧ (0≤Y ∧ Y≤y) ∧ X+Y=t := by
    by_cases small : t≤x
    · exact ⟨t,0,⟨nt,small⟩,⟨le_rfl,uy⟩,add_zero _⟩
    · exact ⟨x,t-x,⟨ux,le_rfl⟩,⟨by linarith,by dsimp [t];linarith⟩,by ring⟩
  obtain ⟨X,Y,xok,yok,total⟩:=pick
  dsimp [t] at total
  exact ⟨a,b,c,d,X,Y,⟨pa.le,le_rfl⟩,⟨pb.le,le_rfl⟩,⟨pc.le,le_rfl⟩,⟨pd.le,le_rfl⟩,
    xok,yok,by linarith,full_price good ns diff xok.1 yok.1 (by linarith)⟩

end
end SparseHalfSuite.Graphon.Third.Border
#print axioms SparseHalfSuite.Graphon.Third.Border.pivot
#print axioms SparseHalfSuite.Graphon.Third.Border.partial_selection
#print axioms SparseHalfSuite.Graphon.Third.Border.selection
