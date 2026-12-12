import Rigidity_Classes
open Finset R3Spectral
namespace SparseHalfSuite.Twins
noncomputable section
variable {ι : Type} [Fintype ι]

theorem quotient_parameters {A : M ι} [Fintype (Class A)] [DecidableEq (Class A)]
    (sym : symm A) (diag : ∀ i,A i i=0) (binary : ∀ i j,A i j=0 ∨ A i j=1)
    (tri : ∀ i j k,A i j*A j k*A k i=0)
    {w : V ι} (hw : capacities w) (positive : ∀ i,0<w i) {D c : ℝ} (sep : c<D)
    (dz : degreeDefect A w D=0) (pz : pairDefect A w D c=0) :
    let Q := quotientAdj A sym
    let t := (D^2-c*(1-D))/(D-c)
    (Fintype.card (Class A):ℝ)*t=1 ∧
    (∀ u,t*(∑ k,Q u k)=D) ∧
    (∀ u v,u≠v → Q u v=0 → t*(∑ k,Q u k*Q v k)=c) ∧
    (∀ u, Q u u=0) ∧ (∀ u v k,Q u v*Q v k*Q k u=0) := by
  classical
  let Q := quotientAdj A sym
  let t := (D^2-c*(1-D))/(D-c)
  have ht (u : Class A) : push (project A) w u=t :=
    quotient_capacities sym diag binary tri hw positive sep dz pz u
  have mass := (push_capacity (project A) hw).2
  simp only [ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at mass
  refine ⟨mass,?_,?_,?_,?_⟩
  · intro u; induction u using Quotient.inductionOn with
    | _ i =>
      have test := push_test (project A) w (Q (project A i))
      simp only [ht,Q,quotient_entry,←mul_sum] at test
      have deg := degree_of_zero positive dz i
      unfold row at deg
      exact test.trans (by simpa [mul_comm] using deg)
  · intro u v
    induction u using Quotient.inductionOn with
    | _ i =>
      induction v using Quotient.inductionOn with
      | _ j =>
        intro diff miss
        change A i j=0 at miss
        have cap a b : A a b≤1 := (binary a b).elim (fun h=>by linarith) (fun h=>h.le)
        have eq := pair_of_zero positive cap pz miss
        have ne : codeg A w i j≠D := by
          intro d
          have roweq := (same_row_iff positive binary (degree_of_zero positive dz) i j).mpr d
          exact diff ((same_class A i j).mpr (funext roweq))
        have test := push_test (project A) w (fun k=>Q (project A i) k*Q (project A j) k)
        simp only [ht,Q,quotient_entry,←mul_sum] at test
        exact test.trans (by simpa [codeg,mul_assoc] using eq.resolve_right ne)
  · intro u;induction u using Quotient.inductionOn with
    | _ i => exact diag i
  · intro u v k
    induction u using Quotient.inductionOn with
    | _ i =>
      induction v using Quotient.inductionOn with
      | _ j =>
        induction k using Quotient.inductionOn with
        | _ l => exact tri i j l

end
end SparseHalfSuite.Twins
#print axioms SparseHalfSuite.Twins.quotient_parameters
