import Rigidity_ClebschIso
import Rigidity_Quotient
import Rigidity_ParityModel
open Finset R3Spectral
namespace SparseHalfSuite.Twins
open FiveNeighbours
noncomputable section

theorem finite_clebsch {I : Type} [Fintype I] {A : M I}
    [Fintype (Class A)] [DecidableEq (Class A)]
    (sy : symm A) (diag : ∀ i,A i i=0) (bin : ∀ i j,A i j=0 ∨ A i j=1)
    (tri : ∀ i j k,A i j*A j k*A k i=0)
    {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (dz : degreeDefect A w (5/16)=0) (pz : pairDefect A w (5/16) (1/8)=0) :
    (∃ e : Class A ≃ Fin 16,∀ i j,
      A i j=FiniteCheck.realMatrix FiniteCheck.Clebsch.adjacent (e (project A i)) (e (project A j))) ∧
    beta A w=1/64 := by
  classical
  let Q := quotientAdj A sy
  let E (i j : Class A) := Q i j=1
  letI : DecidableRel E := Classical.decRel _
  obtain ⟨order,deg,codeg,zero,free⟩ :=
    quotient_parameters sy diag bin tri hw positive (by norm_num : (1/8:ℝ)<5/16) dz pz
  norm_num at order deg codeg
  have B (i j : Class A) : Q i j=0 ∨ Q i j=1 := Quotient.inductionOn₂ i j bin
  have symQ (i j : Class A) : Q i j=Q j i := Quotient.inductionOn₂ i j sy
  have entry (i j : Class A) : Q i j=if E i j then 1 else 0 := by
    rcases B i j with z|o
    · simp [E,z]
    · simp [E,o]
  have neighbor_count i : ((neighbors E i).card:ℝ)=∑ j,Q i j := by
    simp only [entry,neighbors,Finset.sum_boole]
  have trace_count i j : ((trace E i j).card:ℝ)=∑ k,Q i k*Q j k := by
    have eq : trace E i j=univ.filter (fun k=>E i k ∧ E j k) := by
      ext k;simp [trace,neighbors]
    rw [eq]
    have mask k : Q i k*Q j k=(if E i k ∧ E j k then 1 else 0) := by
      rw [entry i k,entry j k]
      by_cases hi : E i k <;> by_cases hj : E j k <;> simp [hi,hj]
    simp only [mask,Finset.sum_boole]
  have ord : Fintype.card (Class A)=16 := by exact_mod_cast (show (Fintype.card (Class A):ℝ)=16 by linarith)
  have H : Strong E := by
    refine ⟨fun i j h=>(symQ j i).trans h,fun i h=>?_,fun i j k ij jk ki=>?_,fun i=>?_,fun i j ne non=>?_⟩
    · change Q i i=1 at h;have hz : Q i i=0 := zero i;linarith
    · have h : Q i j*Q j k*Q k i=0 := free _ _ _
      rw [ij,jk,ki] at h;norm_num at h
    · have de := deg i
      change (1/16:ℝ)*(∑ j,Q i j)=5/16 at de
      exact_mod_cast (show ((neighbors E i).card:ℝ)=5 by rw [neighbor_count];linarith)
    · have co := codeg i j ne ((B i j).resolve_right non)
      change (1/16:ℝ)*(∑ k,Q i k*Q j k)=1/8 at co
      exact_mod_cast (show ((trace E i j).card:ℝ)=2 by rw [trace_count];linarith)
  have nonempty : Nonempty (Class A) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨e,iso⟩ := rooted_isomorphism E H ord (Classical.choice nonempty)
  let K := FiniteCheck.realMatrix FiniteCheck.Clebsch.adjacent
  have kernel (i j : Class A) : Q i j=K (e i) (e j) := by
    rw [entry]
    change (if E i j then (1:ℝ) else 0)=(if FiniteCheck.Clebsch.adjacent (e i) (e j) then 1 else 0)
    by_cases h : E i j
    · have h' : FiniteCheck.Clebsch.adjacent (e i) (e j)=true := (iso i j).mp h
      simp [h,h']
    · have h' : ¬FiniteCheck.Clebsch.adjacent (e i) (e j)=true := fun e'=>h ((iso i j).mpr e')
      simp [h,h']
  have pull (i j : I) := kernel (project A i) (project A j)
  refine ⟨⟨e,pull⟩,?_⟩
  have mass u := quotient_capacities sy diag bin tri hw positive (by norm_num : (1/8:ℝ)<5/16) dz pz u
  norm_num at mass
  have uniform : push e (push (project A) w)=Regular.uniform (Fin 16) := by
    funext j
    have match_j (i : Class A) : e i=j ↔ i=e.symm j := e.apply_eq_iff_eq_symm_apply
    change (∑ i,if e i=j then push (project A) w i else 0)=_
    simp [match_j,mass,Regular.uniform,Regular.orderR]
  have h₁ := ParityModel.complete_pullback (project A) Q hw
  change beta A w=beta Q _ at h₁
  rw [h₁,show Q=(fun i j=>K (e i) (e j)) from funext (fun i=>funext (kernel i)),
    ParityModel.complete_pullback e K (push_capacity _ hw),uniform]
  exact FiniteCheck.Clebsch.exact_half
end
end SparseHalfSuite.Twins
#print axioms SparseHalfSuite.Twins.finite_clebsch
