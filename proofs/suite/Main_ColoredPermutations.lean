import Main_ColoredSample
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts
noncomputable section
variable {I : Type} [Fintype I] {n : ℕ}

def permutedSamples (s : Equiv.Perm (Fin n)) : (Fin n→I) ≃ (Fin n→I) where
  toFun u := u ∘ s
  invFun u := u ∘ s.symm
  left_inv u := by funext i;simp
  right_inv u := by funext i;simp

theorem expectation_permutation (w : V I) (s : Equiv.Perm (Fin n)) (F : V (Fin n→I)) :
    average (sample w n) (fun u=>F (u ∘ s))=average (sample w n) F := by
  let e := permutedSamples (I:=I) s
  have invariant u : sample w n (e u)=sample w n u := Equiv.prod_comp s (fun i=>w (u i))
  have mass := Equiv.sum_comp e (fun u=>sample w n u*F u)
  simp_rw [invariant] at mass;exact mass

noncomputable local instance : Fintype (Equiv.Perm (Fin n)) :=
  Fintype.ofInjective (fun s : Equiv.Perm (Fin n)=>(s : Fin n→Fin n)) (fun _ _ h=>Equiv.ext (congrFun h))

def symmetrize (F : V (Fin n→I)) (u : Fin n→I) : ℝ :=
  (∑ s : Equiv.Perm (Fin n), F (u ∘ s))/(Fintype.card (Equiv.Perm (Fin n)):ℝ)

theorem expectation_symmetrize (w : V I) (F : V (Fin n→I)) :
    average (sample w n) (symmetrize F)=average (sample w n) F := by
  let π := sample w n
  let count : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have pos : 0<count := by dsimp [count];exact_mod_cast (Fintype.card_pos (α:=Equiv.Perm (Fin n)))
  have av (s : Equiv.Perm (Fin n)) : (∑ u,π u*F (u ∘ s))=average π F := expectation_permutation w s F
  change (∑ u,π u*((∑ s : Equiv.Perm (Fin n),F (u ∘ s))/count))=_
  apply (mul_left_inj' pos.ne').mp
  have term u : π u*((∑ s : Equiv.Perm (Fin n),F (u ∘ s))/count)*count=
      ∑ s : Equiv.Perm (Fin n),π u*F (u ∘ s) := by rw [←mul_sum,mul_assoc,div_mul_cancel₀ _ pos.ne']
  rw [Finset.sum_mul];simp_rw [term];rw [sum_comm]
  simp only [av,sum_const,nsmul_eq_mul]
  change count*average π F=_;ring
omit [Fintype I] in
/-- Reordering a tuple after sampling cannot alter its averaged flag value. -/
theorem symmetrize_invariant (F : V (Fin n→I)) (s : Equiv.Perm (Fin n)) (u : Fin n→I) :
    symmetrize F (u ∘ s)=symmetrize F u := by
  let e := Equiv.mulLeft s
  have eq := Equiv.sum_comp e (fun t : Equiv.Perm (Fin n)=>F (u ∘ t))
  exact congrArg (fun v : ℝ=>v/(Fintype.card (Equiv.Perm (Fin n)):ℝ)) eq

/-- A rational row on unlabelled types can be checked on one representative of
each type. Sampling may pick a vertex more than once. -/
theorem orbit_row_expectation {K J : Type} [Fintype K] [DecidableEq K]
    (w : V I) (key : (Fin n→I)→K) (representative : K→Fin n→J) (F : V (Fin n→I)) (G : V (Fin n→J))
    (score : K→ℚ)
    (matchKey : ∀ u,∃ s : Equiv.Perm (Fin n), ∀ t : Equiv.Perm (Fin n),
      F (u ∘ t)=G (representative (key u) ∘ s ∘ t))
    (table : ∀ k,(score k:ℝ)=symmetrize G (representative k)) :
    average (typeMass (sample w n) key) (fun k=>(score k:ℝ))=average (sample w n) F := by
  have point u : (score (key u):ℝ)=symmetrize F u := by
    obtain ⟨s,hs⟩ := matchKey u
    rw [table,←symmetrize_invariant G s (representative (key u))]
    unfold symmetrize
    congr 1
    exact sum_congr rfl (fun t _=>(hs t).symm)
  rw [type_integral]
  simp_rw [point]
  exact expectation_symmetrize w F

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.expectation_permutation
#print axioms SparseHalfSuite.ColoredCuts.expectation_symmetrize
#print axioms SparseHalfSuite.ColoredCuts.symmetrize_invariant
#print axioms SparseHalfSuite.ColoredCuts.orbit_row_expectation
