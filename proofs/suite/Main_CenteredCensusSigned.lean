import Main_SphericalExactExamples
open Finset R3Spectral
namespace SparseHalfSuite.CenteredCensus
open FiniteCheck Regular SphericalHalf SphericalExact
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]

/-- A nonconstant sign mode of a uniform regular graph supplies a centered
Gram on precisely the original sites. Its cost is computed on their edges. -/
theorem signed_centered_cost {A : M I} (sy : symm A) {d e : ℝ} (distinct : e ≠ d)
    (degree : ∀ i, row A (fun _=>1) i=d) {z : V I}
    (sg : ∀ i, z i=1 ∨ z i= -1) (ev : ∀ i, row A z i=e*z i) :
    completion z ∈ corr ∧ (∀ i,row (completion z) (uniform I) i=0) ∧
        gramCost A (uniform I) (completion z)=(d+e)/(2*orderR I) := by
  have bal:=balanced_eigen sy distinct degree ev
  have sq i : (z i)^2=1 := by rcases sg i with h|h <;> rw [h] <;> norm_num
  have box i : -1≤z i ∧ z i≤1 := by rcases sg i with h|h <;> rw [h] <;> norm_num
  have entry (i j:I) : completion z i j=z i*z j := by simp [completion,sq]
  refine ⟨private_corr box,?_,?_⟩
  · intro i
    simp only [row,entry,uniform,←Finset.sum_mul,←Finset.mul_sum,bal,mul_zero,zero_mul]
  · have ray : dotCost A (completion z)=form A z z := by
      simp only [dotCost,entry,form,row,Finset.mul_sum]
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _;ring
    have en : form A z z=e*orderR I := by
      have term i : z i*(e*z i)=e := by rcases sg i with h|h <;> rw [h] <;> ring
      simp [form,ev,term,orderR,nsmul_eq_mul,mul_comm]
    rw [uniform_bill A d degree,ray,en]
    have hn : 0<orderR I := by exact_mod_cast Fintype.card_pos (α:=I)
    field_simp
    ring

/-- The archival balanced sign vector is a feasible centered optimal trial on
the uniform hundred-vertex graph. -/
theorem higman_sims_trial :
    let A:=realMatrix (adj R2Controls.g1 (n:=100))
    let w:=uniform (Fin 100)
    ∃ X : M (Fin 100), X∈corr ∧ (∀ i,row X w i=0) ∧ gramCost A w X=7/100 := by
  let a:=adj R2Controls.g1 (n:=100)
  let A:=realMatrix a
  let z:=signed 1143473279611443785385939486454 (n:=100)
  obtain ⟨sym,degree,ev,_⟩:=higman_sims_table
  have E (i j : Fin 100) : ((value R2Controls.g1 i j:ℤ):ℝ)=A i j := cast_entry a i j
  have reg (i : Fin 100) : row A (fun _=>1) i=(22:ℝ) := by
    have e:=congrArg (fun q:ℤ=>(q:ℝ)) (degree i)
    push_cast at e;simpa only [row,mul_one,E] using e
  have signs (i : Fin 100) : (z i:ℝ)=1 ∨ (z i:ℝ)= -1 := by
    by_cases h : (1143473279611443785385939486454:Nat).testBit i = true <;> simp [z,signed,h]
  have eigen i : row A (fun j=>(z j:ℝ)) i= (-8:ℝ)*(z i:ℝ) := by
    have e:=real_row_of_int a z (-8) (show ∀ i,(∑ j,intRow a i j*z j)= -8*z i from ev) i
    simpa using e
  have sy : symm A := by intro i j;simp [A,a,realMatrix,sym i j]
  obtain ⟨valid,bal,bill⟩:=signed_centered_cost sy (by norm_num :(-8:ℝ)≠22) reg signs eigen
  exact ⟨_,valid,bal,bill.trans (by norm_num [orderR])⟩

end
end SparseHalfSuite.CenteredCensus
#print axioms SparseHalfSuite.CenteredCensus.signed_centered_cost
#print axioms SparseHalfSuite.CenteredCensus.higman_sims_trial
