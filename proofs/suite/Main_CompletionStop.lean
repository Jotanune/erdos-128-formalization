import Main_RegionalSections
import Rigidity_ExteriorIndependent
open Finset R3Spectral
namespace SparseHalfSuite.Completion
open Cuts Minimum PathStructure DegreeReduction FiniteRows TraceCut
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}

/-- Add mass at a single unused site to a section, with the exact edge bill. -/
theorem buy_site (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (B : Finset I) {v : I} (outside : v∉B) {k : ℝ} (k0 : 0≤k) (kw : k≤w v) :
    let f := fun i=>shore w B i+k*atom v i
    (∀ i,0≤f i ∧ f i≤w i) ∧ (∑ i,f i)=value w B+k ∧
    energy (matrixOf E) f=energy (matrixOf E) (shore w B)+k*row (matrixOf E) (shore w B) v := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro j;by_cases eq : j=v
    · subst j;simp [shore,outside,atom,k0,kw]
    · by_cases inside : j∈B <;> simp [shore,inside,atom,eq,hw.1 j]
  · simp [sum_add_distrib,←mul_sum,shore,atom,value]
  · have tr := Deletion.matrix_triangle E sy ir tf
    exact one_site_shift tr.symmetry v (tr.diagonal v) _ _

/-- Either all cheap purchases reach half mass or a maximal discrete section has only expensive neighbours left. -/
theorem greedy_stop (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (hw : capacities w) (A : Finset I) (ind : Independent E A) (small : value w A<1/2) :
    let a := value w A
    let k := 1/2-a
    beta (matrixOf E) w≤k^2 ∨ ∃ B, A⊆B ∧ value w B<1/2 ∧
      energy (matrixOf E) (shore w B)≤k*(value w B-a) ∧
      ∀ v∉B,k<row (matrixOf E) (shore w B) v := by
  classical
  let a := value w A
  let k := 1/2-a
  let M := matrixOf E
  let ok (B : Finset I) := A⊆B ∧ value w B≤1/2 ∧ energy M (shore w B)≤k*(value w B-a)
  let family := (univ : Finset (Finset I)).filter ok
  have start : A∈family := mem_filter.mpr ⟨mem_univ _,Subset.rfl,small.le,
    by simp [a,M,independent_zero w ind]⟩
  obtain ⟨B,hB,maximal⟩ := exists_max_image family Finset.card ⟨A,start⟩
  obtain ⟨incl,quota,bill⟩ := (mem_filter.mp hB).2
  let b := value w B
  by_cases full : b=1/2
  · left
    have cap (i : I) : shore w B i≤w i := by unfold shore;split <;> first | exact le_rfl | exact hw.1 i
    have h : shore w B∈halves w := ⟨fun i=>⟨shore_nonneg hw _ i,cap i⟩,by simpa [b,value,shore] using full⟩
    have paid := (beta_le (A:=M) hw h).trans bill
    change beta M w≤k^2
    change beta M w≤k*(b-a) at paid
    rw [full] at paid;simpa [k,pow_two] using paid
  · have below : b<1/2 := lt_of_le_of_ne quota full
    by_cases closed : ∀ v∉B,k<row M (shore w B) v
    · exact Or.inr ⟨B,incl,below,bill,closed⟩
    · push_neg at closed
      obtain ⟨v,out,cheap⟩ := closed
      by_cases endpt : 1/2-b≤w v
      · left
        obtain ⟨cap,quota',cost⟩ := buy_site sy ir tf hw B out (sub_nonneg.mpr below.le) endpt
        have h : (fun i=>shore w B i+(1/2-b)*atom v i)∈halves w :=
          ⟨cap,by rw [quota'];change b+(1/2-b)=1/2;ring⟩
        have paid := beta_le (A:=M) hw h
        have charge := mul_le_mul_of_nonneg_left cheap (sub_nonneg.mpr below.le)
        rw [cost] at paid
        change energy M (shore w B)≤k*(b-a) at bill
        change beta M w≤k^2
        dsimp only [k] at *
        nlinarith only [paid,bill,charge]
      · exfalso
        obtain ⟨_,_,cost⟩ := buy_site sy ir tf hw B out (hw.1 v) le_rfl
        have profile : (fun i=>shore w B i+w v*atom v i)=shore w (insert v B) := by
          funext i;by_cases eq : i=v
          · subst i;simp [shore,out,atom]
          · by_cases mem : i∈B <;> simp [shore,mem,atom,eq]
        rw [profile] at cost
        have mass : value w (insert v B)=w v+b := sum_insert out
        have charge := mul_le_mul_of_nonneg_left cheap (hw.1 v)
        have keep : insert v B∈family := by
          refine mem_filter.mpr ⟨mem_univ _,incl.trans (subset_insert ..),?_,?_⟩
          · rw [mass];linarith
          · rw [mass];change energy M (shore w B)≤k*(b-a) at bill
            nlinarith only [bill,cost,charge]
        have card := maximal _ keep
        rw [card_insert_of_notMem out] at card;omega
end
end SparseHalfSuite.Completion
#print axioms SparseHalfSuite.Completion.buy_site
#print axioms SparseHalfSuite.Completion.greedy_stop

