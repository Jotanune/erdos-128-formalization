import Inertia_SlackBranch
open Finset R3Spectral
namespace SparseHalfSuite.Balance
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def saturatedSites (w f : V I):=univ.filter (fun i=>f i=w i)

theorem extreme_branch_label {w f : V I} (hw : capacities w) (hf : f∈halves w)
    (one : (partialSites w f).card≤1) :
    ∃ (S : Finset I) (r : I),S=saturatedSites w f ∧ r∉S ∧ f=fillBranch w S r ∧
      (∀ j,j∉S → j≠r → f j=0) := by
  classical
  let S:=saturatedSites w f
  have membership (i : I) : i∈S ↔ f i=w i := by simp [S,saturatedSites]
  have free : ∃ r,r∉S := by
    by_contra! h
    have same : f=w := funext (fun i=>(membership i).mp (h i))
    have masses:=hf.2;rw [same,hw.2] at masses;norm_num at masses
  have pick : ∃ r,r∉S ∧ (∀ j,j∉S → j≠r → f j=0) := by
    by_cases some : (partialSites w f).Nonempty
    · obtain ⟨r,hr⟩:=some
      have pr := (mem_filter.mp hr).2
      refine ⟨r,fun h=>pr.2.ne ((membership r).mp h),?_⟩
      intro j outside distinct
      by_contra nonzero
      have pos:0<f j:=lt_of_le_of_ne (hf.1 j).1 (Ne.symm nonzero)
      have room:=lt_of_le_of_ne (hf.1 j).2 (fun h=>outside ((membership j).mpr h))
      exact distinct ((Finset.card_le_one.mp one) j (mem_filter.mpr ⟨mem_univ _,pos,room⟩) r hr)
    · obtain ⟨r,hr⟩:=free
      refine ⟨r,hr,?_⟩;intro j outside _
      by_contra nonzero
      exact some ⟨j,mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hf.1 j).1 (Ne.symm nonzero),
        lt_of_le_of_ne (hf.1 j).2 (fun h=>outside ((membership j).mpr h))⟩⟩
  obtain ⟨r,hr,zeros⟩:=pick
  have mask (i : I):f i=shore w S i+f r*atom r i := by
    by_cases e : i=r
    · subst i;simp [shore,hr,atom]
    · by_cases s : i∈S
      · simp [shore,s,atom,e,(membership i).mp s]
      · simp [shore,s,atom,e,zeros i s e]
  have total:=calc
    (1/2:ℝ)=∑ i,f i:=hf.2.symm
    _=(∑ i,shore w S i)+f r := by
      conv_lhs => arg 2;intro i;rw [mask i]
      rw [sum_add_distrib,←mul_sum];simp [atom]
  refine ⟨S,r,rfl,hr,?_,zeros⟩
  funext i;rw [mask i];unfold fillBranch;rw [show 1/2-(∑ j,shore w S j)=f r by linarith only [total]]
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.extreme_branch_label
