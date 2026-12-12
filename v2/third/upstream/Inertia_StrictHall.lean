import Main_RegionalSections
import Main_SupportDegree
open Finset R3Spectral
namespace SparseHalfSuite.Minimum
open PathStructure DegreeReduction Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

def neighbours (E : I→I→Prop) [DecidableRel E] (S : Finset I) := univ.filter (fun j=>∃ i∈S,E i j)

theorem strict_hall (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (minOrder : MinimalOrder (Fintype.card I)) {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (bad : 1/50<beta (matrixOf E) w) (S : Finset I) (non : S.Nonempty) (ind : Independent E S) :
    value w S<value w (neighbours E S) := by
  classical
  by_contra! no
  let a:=value w S
  let N:=neighbours E S
  let R:=(S∪N)ᶜ
  let l:=value w R
  let m:=1-2*a
  let A:=matrixOf E
  obtain ⟨i0,present⟩:=non
  have ap : 0<a := (positive i0).trans_le (single_le_sum (f:=w) (fun i _=>hw.1 i) present)
  have short : a<1/2 := by by_contra! h;have upper:=large_independent hw S ind h;linarith
  have mp : 0<m := by dsimp [m];linarith
  have dis : Disjoint S N := by
    apply Finset.disjoint_left.mpr;intro j hj hN
    obtain ⟨i,hi,edge⟩:=(mem_filter.mp hN).2;exact ind i hi j hj edge
  have total : a+value w N+l=1 := by
    dsimp [a,l,R,value];rw [←sum_union dis,sum_add_sum_compl];exact hw.2
  have room : m≤l := by change value w N≤a at no;dsimp [m];linarith
  have lp:=mp.trans_le room
  let p i:=shore w R i/l
  have law : capacities p := ⟨fun i=>div_nonneg (shore_nonneg hw R i) lp.le,by
    simp only [p,div_eq_mul_inv,←sum_mul]
    have sum : (∑ i,shore w R i)=l := by simp [l,value,shore]
    rw [sum,mul_inv_cancel₀ lp.ne']⟩
  have away {i} (hi : i∈S) : i∉R := fun hr=>(mem_compl.mp hr) (mem_union_left _ hi)
  have zero : p i0=0 := by simp [p,shore,away present]
  obtain ⟨f,hf,ef,_⟩:=optimum A law
  have cheap:=small_face sy ir tf minOrder law i0 zero
  have support {i} (hi : i∉R) : f i=0 := by
    apply le_antisymm _ (hf.1 i).1;simpa [p,shore,hi] using (hf.1 i).2
  let U:=shore w S
  have offered : (fun i=>1*U i+m*f i)∈halves w := by
    refine ⟨fun i=>⟨by have := shore_nonneg hw S i;dsimp [U];nlinarith only [this,mul_nonneg mp.le (hf.1 i).1],?_⟩,?_⟩
    · by_cases hi : i∈S
      · simp [U,shore,hi,support (away hi)]
      · have d : m*f i≤l*f i := mul_le_mul_of_nonneg_right room (hf.1 i).1
        have h:=(le_div_iff₀ lp).mp ((hf.1 i).2 : f i≤shore w R i/l)
        have lower : shore w R i≤w i := by by_cases hr : i∈R <;> simp [shore,hr,hw.1 i]
        simp only [U,shore,if_neg hi,one_mul,zero_add];linarith
    · have su : (∑ i,U i)=a := by simp [U,a,shore,value]
      simp only [sum_add_distrib,one_mul,←mul_sum,su,hf.2];dsimp [m];ring
  have cross : form A U f=0 := by
    unfold form;apply sum_eq_zero;intro i _
    by_cases hi : i∈S
    · have z : row A f i=0 := by
        unfold row;apply sum_eq_zero;intro j _
        by_cases ij : E i j
        · have jn : j∉R := fun hr=>mem_compl.mp hr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,i,hi,ij⟩))
          rw [support jn,mul_zero]
        · simp [A,matrixOf,ij]
      rw [z,mul_zero]
    · simp [U,shore,hi]
  have sym : symm A := fun i j=>by simp only [A,matrixOf,show E i j ↔ E j i from ⟨fun h=>sy h,fun h=>sy h⟩]
  have price:=beta_le (A:=A) hw offered
  have e:=R4Rounding.splitCost A sym U f 1 m
  change energy A _=1^2*energy A U+m^2*energy A f+1*m*form A U f at e
  have empty : energy A U=0 := TraceCut.independent_zero w ind
  rw [e,empty,cross,ef] at price
  have upper:=mul_le_mul_of_nonneg_left cheap (sq_nonneg m)
  have shrink : m^2<1 := by have gain:=mul_pos (show 0<1-m by dsimp [m];linarith) (show 0<1+m by linarith);nlinarith only [gain]
  change 1/50<beta A w at bad
  nlinarith only [price,upper,shrink,bad]
end
end SparseHalfSuite.Minimum
#print axioms SparseHalfSuite.Minimum.strict_hall

