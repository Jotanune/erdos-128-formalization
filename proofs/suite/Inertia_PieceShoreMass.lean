import Inertia_PetersenPrice
import Inertia_PieceOddCycle
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open TraceCut Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in theorem shore_moment (p : V I) (nn : ∀ i,0≤p i) (S : Finset I) {t : I}
    (inside : t∈S) (maximal : ∀ i∈S,p i≤p t) (positive : 0<value p S) :
    (∑ i∈S,p i^2)≤(value p S)^2*PieceCover.momentUnit (p t/value p S) := by
  let a := value p S
  let T := S.erase t
  have full : (∑ i∈T,p i)+p t=a := sum_erase_add _ _ inside
  have split : (∑ i∈T,p i^2)+p t^2=∑ i∈S,p i^2 := sum_erase_add _ _ inside
  have linear := sum_le_sum (s:=S) (fun i hi=>mul_le_mul_of_nonneg_left (maximal i hi) (nn i))
  have square := sum_le_sum (s:=T) (fun i hi=>mul_le_mul_of_nonneg_left
    (single_le_sum (f:=p) (fun j _=>nn j) hi) (nn i))
  simp only [←Finset.sum_mul,←sq] at linear square
  change _≤a^2*PieceCover.momentUnit (p t/a)
  unfold PieceCover.momentUnit
  by_cases small : 2*(p t/a)≤1
  · rw [if_pos small]
    calc
      _ ≤ a*p t := linear
      _ = a^2*(p t/a) := by field_simp [show a≠0 from ne_of_gt positive];ring
  · rw [if_neg small]
    have aux : a^2*((p t/a)^2+(1-p t/a)^2)=(p t)^2+(a-p t)^2 := by
      field_simp [show a≠0 from ne_of_gt positive]
    have rest : (∑ i∈T,p i)=a-p t := by linarith only [full]
    rw [rest] at square
    rw [aux];linarith only [split,square]

theorem shore_ratio_guards {E : I→I→Prop} [DecidableRel E] {p : V I} (hp : capacities p)
    (A : Finset I) (B : Finset I) (tot : value p A+value p B=1) (big : value p B≤value p A)
    (acrossA : ∀ i∈A, traceRow E univ i⊆B) (acrossB : ∀ i∈B,traceRow E univ i⊆A)
    (heavy : ∀ i,(8/15)*(1-p i)<value p (traceRow E univ i))
    {i j : I} (ia : i∈A) (jb : j∈B) (a' : ∃ v∈A,v≠i) (b' : ∃ v∈B,v≠j) :
    1/2≤value p A ∧ value p A≤7/11 ∧ 8*p i≤7*value p B ∧ 8*p j≤7*value p A := by
  have left v (inA : v∈A) := (heavy v).trans_le (mass_mono hp.1 (acrossA v inA))
  have right v (inB : v∈B) := (heavy v).trans_le (mass_mono hp.1 (acrossB v inB))
  obtain ⟨k,ka,ki⟩ := a'
  obtain ⟨l,lb,lj⟩ := b'
  have pair {S : Finset I} {u v : I} (hu : u∈S) (hv : v∈S) (ne : v≠u) :
      p u+p v≤value p S := by
    have le := single_le_sum (f:=p) (fun z _=>hp.1 z) (mem_erase.mpr ⟨ne,hv⟩ : v∈S.erase u)
    have add := sum_erase_add S p hu
    change _≤∑ z∈S,p z;linarith
  have a2 := pair ia ka ki
  have b2 := pair jb lb lj
  exact ⟨by linarith,by linarith [left i ia,left k ka],by linarith [left k ka],by linarith [right l lb]⟩
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.shore_moment
#print axioms SparseHalfSuite.PetersenPieces.shore_ratio_guards
