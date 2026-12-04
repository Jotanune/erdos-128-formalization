import Main_DensityUniformPartner

open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
noncomputable section

/-- After relabelling a fixed matching, the expected cost of the edge at a fixed
endpoint is the average over the other endpoints. The identity is undivided. -/
theorem sum_partner_price {S : Type} [Fintype S] [DecidableEq S]
    (τ : Equiv.Perm S) (free : ∀ a,τ a ≠ a) (i : S) (F : S→ℝ) :
    ((Fintype.card S-1 : ℕ):ℝ)*(∑ σ : Equiv.Perm S,F (relabelPartner τ σ i)) =
    (Fintype.card (Equiv.Perm S):ℝ)*((∑ u,F u)-F i) := by
  classical
  let proj (σ : Equiv.Perm S) := relabelPartner τ σ i
  let d (u : S) := Fintype.card {σ : Equiv.Perm S // proj σ = u}
  have mass : (∑ σ : Equiv.Perm S,F (proj σ))=∑ u,(d u:ℝ)*F u := by
    have e := Equiv.sum_comp (Equiv.sigmaFiberEquiv proj) (fun σ=>F (proj σ))
    rw [←e,Fintype.sum_sigma]
    apply sum_congr rfl
    intro u _
    have eq (s : {σ : Equiv.Perm S // proj σ=u}) : F (proj ((Equiv.sigmaFiberEquiv proj) ⟨u,s⟩))=F u :=
      congrArg F s.2
    simp only [eq,sum_const,card_univ,nsmul_eq_mul,d]
  have z : d i=0 := Fintype.card_eq_zero_iff.mpr ⟨fun s=>relabelPartner_ne τ s.1 free i s.2⟩
  change _*(∑ σ : Equiv.Perm S,F (proj σ))=_
  rw [mass,←Finset.add_sum_erase univ (fun u=>(d u:ℝ)*F u) (mem_univ i),z]
  simp only [Nat.cast_zero,zero_mul,zero_add]
  rw [←Finset.add_sum_erase univ F (mem_univ i),add_sub_cancel_left,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro u hu
  have p := uniform_partner_count τ free i u (Finset.ne_of_mem_erase hu).symm
  have h : ((Fintype.card S-1:ℕ):ℝ)*(d u:ℝ)=Fintype.card (Equiv.Perm S) := by exact_mod_cast p
  rw [←mul_assoc,h]

/-- At least one relabelling meets the mean cost. The prices may have either sign. -/
theorem exists_partner_price {S : Type} [Fintype S] [DecidableEq S]
    (τ : Equiv.Perm S) (free : ∀ a,τ a≠a) (F : S→S→ℝ) (size : 1<Fintype.card S) :
    ∃ σ : Equiv.Perm S, (∑ i,F i (relabelPartner τ σ i)) ≤
      ((∑ i,∑ j,F i j)-(∑ i,F i i))/(Fintype.card S-1:ℕ) := by
  classical
  let D : ℝ := ((Fintype.card S-1:ℕ):ℝ)
  let N : ℝ := Fintype.card (Equiv.Perm S)
  have dp : 0<D := by dsimp [D];exact_mod_cast (show 0<Fintype.card S-1 by omega)
  have total : D*(∑ σ : Equiv.Perm S,∑ i,F i (relabelPartner τ σ i)) =
      N*((∑ i,∑ j,F i j)-(∑ i,F i i)) := by
    rw [sum_comm,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
    exact sum_congr rfl (fun i _=>sum_partner_price τ free i (F i))
  by_contra! h
  have strict := Finset.sum_lt_sum_of_nonempty univ_nonempty (fun σ _=>h σ)
  simp only [sum_const,card_univ,nsmul_eq_mul] at strict
  have hh := mul_lt_mul_of_pos_left strict dp
  change D*(N*((_ - _)/D)) < D*(∑ σ : Equiv.Perm S,∑ i,F i (relabelPartner τ σ i)) at hh
  rw [total] at hh
  field_simp [dp.ne'] at hh

end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.sum_partner_price
#print axioms SparseHalfSuite.CubicLaw.exists_partner_price
