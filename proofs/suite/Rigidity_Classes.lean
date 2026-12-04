import Rigidity_Twins
import Inertia_Fibres
open Finset R3Spectral
namespace SparseHalfSuite.Twins
noncomputable section
variable {ι : Type} [Fintype ι]

theorem class_mass {A : M ι} (sym : symm A) (diag : ∀ i,A i i=0)
    (binary : ∀ i j,A i j=0 ∨ A i j=1) (tri : ∀ i j k,A i j*A j k*A k i=0)
    {w : V ι} (hw : capacities w) (positive : ∀ i,0<w i) {D c : ℝ} (sep : c<D)
    (dz : degreeDefect A w D=0) (pz : pairDefect A w D c=0) (i : ι) :
    (∑ j, if A i=A j then w j else 0) = (D^2-c*(1-D))/(D-c) := by
  classical
  have reg := degree_of_zero positive dz
  have cap k l : A k l≤1 := (binary k l).elim (fun h=>by linarith) (fun h=>h.le)
  have entry j : w j*codeg A w i j = c*w j - c*(A i j*w j) +
      (D-c)*(if A i=A j then w j else 0) := by
    rcases binary i j with h|h
    · by_cases eq : A i=A j
      · have d := (same_row_iff positive binary reg i j).mp (congrFun eq)
        rw [if_pos eq,h,d];ring
      · have k := pair_of_zero positive cap pz h
        have d := k.resolve_right (fun k=>eq (funext ((same_row_iff positive binary reg i j).mpr k)))
        rw [if_neg eq,h,d];ring
    · have diff : A i≠A j := by
        intro eq
        have same := congrFun eq j
        rw [h,diag] at same
        norm_num at same
      rw [if_neg diff,h,edge_codegree sym tri w h];ring
  have total := Finset.sum_congr (s₁:=univ) rfl (fun j _=>entry j)
  rw [total_codegree sym w reg] at total
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hw.2] at total
  have degree : (∑ j,A i j*w j)=D := reg i
  rw [degree] at total
  apply common_mass sep
  linarith only [total]

def rowSetoid (A : M ι) : Setoid ι := Setoid.ker (fun i=>A i)
abbrev Class (A : M ι) := Quotient (rowSetoid A)
def project (A : M ι) (i : ι) : Class A := Quotient.mk _ i

omit [Fintype ι] in
theorem same_class (A : M ι) (i j : ι) : project A i=project A j ↔ A i=A j := Quotient.eq

def quotientAdj (A : M ι) (sym : symm A) (u v : Class A) : ℝ :=
  Quotient.liftOn₂ u v (fun i j=>A i j) (by
    intro i j k l hik hjl
    change A i=A k at hik
    change A j=A l at hjl
    exact (congrFun hik j).trans ((sym k j).trans ((congrFun hjl k).trans (sym l k))))

omit [Fintype ι] in
theorem quotient_entry (A : M ι) (hs : symm A) (i j : ι) :
    quotientAdj A hs (project A i) (project A j)=A i j := rfl

theorem quotient_capacities {A : M ι} [DecidableEq (Class A)]
    (sym : symm A) (diag : ∀ i,A i i=0) (binary : ∀ i j,A i j=0 ∨ A i j=1)
    (tri : ∀ i j k,A i j*A j k*A k i=0)
    {w : V ι} (hw : capacities w) (positive : ∀ i,0<w i) {D c : ℝ} (sep : c<D)
    (dz : degreeDefect A w D=0) (pz : pairDefect A w D c=0) (u : Class A) :
    push (project A) w u=(D^2-c*(1-D))/(D-c) := by
  classical
  induction u using Quotient.inductionOn with
  | _ i =>
    have h := class_mass sym diag binary tri hw positive sep dz pz i
    unfold push
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    change (if project A j=project A i then w j else 0)=(if A i=A j then w j else 0)
    by_cases h : A i=A j
    · rw [if_pos ((same_class A j i).mpr h.symm),if_pos h]
    · rw [if_neg (fun e=>h ((same_class A j i).mp e).symm),if_neg h]

end
end SparseHalfSuite.Twins
#print axioms SparseHalfSuite.Twins.class_mass
#print axioms SparseHalfSuite.Twins.same_class
#print axioms SparseHalfSuite.Twins.quotient_entry
#print axioms SparseHalfSuite.Twins.quotient_capacities
