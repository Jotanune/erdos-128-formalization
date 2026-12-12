import R4_Graph
open Finset R3Spectral
namespace R4Sphere
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def Good (A : M ι) (c : ℝ) (p : V ι) := ∃ x : V ι,
  (∀ i,p i=0 → x i=0) ∧ 0<mass p x ∧ en A p x≤(c*(∑ i,p i))*mass p x
theorem integerGood (A : M ι) (tf : TF A) (c : ℝ) (ub : UnweightedSignlessBound c)
    (p : ι → ℕ) (someP : ∃ i,0<p i) : Good A c (fun i=>(p i:ℝ)) := by
  classical
  obtain ⟨i0,hi0⟩:=someP
  letI : Nonempty (Copies p) := ⟨⟨i0,⟨0,hi0⟩⟩⟩
  let v : V ι:=fun i=>(p i:ℝ)
  let N:=∑ i,v i
  let D:=row A v
  obtain ⟨z,hz,hcost⟩:=ub (Copies p) (blow A p) (blowTF tf p)
  let t : V ι:=fun i=>∑ j,z ⟨i,j⟩
  let m : V ι:=fun i=>t i/v i
  let s : V ι:=fun i=>∑ j,(z ⟨i,j⟩-m i)^2
  have v0 (i) : 0≤v i:=by dsimp [v];positivity
  have miss (i) (h:v i=0) : p i=0:=by dsimp [v] at h;exact_mod_cast h
  have emptySum (i) (h:p i=0) (f : Fin (p i) → ℝ) : ∑ j,f j=0 := by
    haveI : IsEmpty (Fin (p i)):=⟨fun j=>by have := j.isLt;omega⟩
    simp
  have support (i) (h:v i=0) : m i=0:=by simp [m,h]
  have tm (i) : v i*m i=t i := by
    by_cases h : v i=0
    · rw [h,zero_mul];exact (emptySum i (miss i h) _).symm
    · dsimp [m];field_simp
  have s0 (i) : 0≤s i:= Finset.sum_nonneg fun j _=>sq_nonneg _
  have split (i) : (∑ j,(z ⟨i,j⟩)^2)=v i*(m i)^2+s i := by
    have exp (j : Fin (p i)) : (z ⟨i,j⟩-m i)^2=(z ⟨i,j⟩)^2-2*m i*z ⟨i,j⟩+(m i)^2:=by ring
    simp only [s,exp,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change _ = v i*(m i)^2+(_-2*m i*t i+v i*(m i)^2)
    rw [←tm];ring
  have quota : (∑ j,(z j)^2)=mass v m+∑ i,s i := by
    rw [Fintype.sum_sigma];simp_rw [split];rw [Finset.sum_add_distrib];rfl
  have cc : (Fintype.card (Copies p):ℝ)=N:=by simp [Copies,Fintype.card_sigma,N,v]
  have splitCost : form (blow A p) z z+ (∑ j,row (blow A p) (fun _=>1) j*(z j)^2)=
      en A v m+∑ i,D i*s i := by
    rw [blowForm,Fintype.sum_sigma]
    simp_rw [blowDeg]
    change form A t t + (∑ i,∑ j,D i*(z ⟨i,j⟩)^2)=_
    simp_rw [←Finset.mul_sum,split,mul_add]
    rw [Finset.sum_add_distrib]
    unfold en
    simp_rw [tm]
    have sm : (∑ i,D i*(v i*(m i)^2))=∑ i,v i*row A v i*(m i)^2 := by
      apply Finset.sum_congr rfl;intro i _;dsimp [D];ring
    rw [sm];ring
  rw [quota] at hz
  rw [splitCost,quota,cc] at hcost
  change Good A c v
  by_cases small : ∃ i,0<v i ∧ D i≤c*N
  · obtain ⟨i,vi,di⟩:=small
    refine ⟨fun j=>if i=j then 1 else 0,?_,?_,?_⟩
    · intro j hj;change (if i=j then (1:ℝ) else 0)=0
      split_ifs with h
      · subst j;exact False.elim ((ne_of_gt vi) hj)
      · rfl
    · simpa only [(unitPay A tf v i).2] using vi
    · rw [(unitPay A tf v i).1,(unitPay A tf v i).2,mul_comm (c*_)]
      exact mul_le_mul_of_nonneg_left di vi.le
  have large (i) (vi:0<v i) : c*N<D i:=lt_of_not_ge (fun h=>small ⟨i,vi,h⟩)
  have pay (i) : c*N*s i≤D i*s i := by
    by_cases h:v i=0
    · have h' : s i=0:=emptySum i (miss i h) _
      simp [h']
    · exact mul_le_mul_of_nonneg_right (large i (lt_of_le_of_ne (v0 i) (Ne.symm h))).le (s0 i)
  have cost : en A v m≤c*N*mass v m := by
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pay i)
    rw [←Finset.mul_sum] at h
    linarith only [h,hcost]
  refine ⟨m,support,?_,cost⟩
  by_contra! h
  have zero : mass v m=0:=le_antisymm h (Finset.sum_nonneg fun i _=>mul_nonneg (v0 i) (sq_nonneg _))
  have each (i) : v i*(m i)^2=0:=(Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (v0 j) (sq_nonneg (m j)))).mp zero i (Finset.mem_univ _)
  have mz : m=0 := by
    funext i;by_cases hh:v i=0
    · exact support i hh
    · have := (mul_eq_zero.mp (each i)).resolve_left hh;simpa using this
  have ez : en A v m=0 := by simp [mz,en,form,row]
  have pos : ∃ i,0<s i := by
    by_contra! h';have sz : ∀ i,s i=0:=fun i=>le_antisymm (h' i) (s0 i)
    simp [zero,sz] at hz
  obtain ⟨i,hi⟩:=pos
  have vi : 0<v i:=by
    by_contra! hh
    have e:=emptySum i (miss i (le_antisymm hh (v0 i))) (fun j=>(z ⟨i,j⟩-m i)^2)
    exact hi.ne' e
  have strict:=Finset.sum_lt_sum (s:=Finset.univ) (fun j _=>pay j)
      ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_right (large i vi) hi⟩
  rw [←Finset.mul_sum] at strict
  rw [zero,ez,zero_add,zero_add] at hcost
  linarith only [strict,hcost]
#print axioms integerGood
end
end R4Sphere
