import Inertia_TransportHall
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def extendedRel (E : I→J→Prop) : Unit⊕I → Unit⊕J → Prop
  | .inr i, .inr j => E i j
  | _, _ => True

def withDummy {K : Type} (x : K→ℝ) (d : ℝ) : Unit⊕K→ℝ
  | .inl _ => d
  | .inr i => x i

theorem extended_sum {K : Type} [Fintype K] (x : K→ℝ) (d : ℝ) :
    (∑ i,withDummy x d i)=d+∑ i,x i := by
  rw [Fintype.sum_sum_type];simp [withDummy]

theorem extended_nonnegative {K : Type} {x : K→ℝ} {d : ℝ} (hx : ∀ i,0≤x i) (hd : 0≤d) :
    ∀ i,0≤withDummy x d i := by rintro (t|i);exact hd;exact hx i

/-- Adding a source of capacity δ and a sink for unspent capacity turns the
deficit version of Hall's inequalities into balanced transport. -/
theorem deficit_transport (E : I→J→Prop) [DecidableRel E] (a : V I) (b : V J)
    (an : ∀ i,0≤a i) (bn : ∀ j,0≤b j) (d : ℝ) (dn : 0≤d)
    (bound : ∀ S : Finset J,(∑ j∈S,b j)-(∑ i∈suppliers E S,a i)≤d) :
    ∃ u : I×J→ℝ,(∀ z,0≤u z) ∧ (∀ i,(∑ j,u (i,j))≤a i) ∧
      (∀ j,incoming u j≤b j) ∧ (∀ i j,¬E i j → u (i,j)=0) ∧
      (∑ j,b j)-d≤∑ j,incoming u j := by
  classical
  let e:= (∑ i,a i)+d-∑ j,b j
  have cap : (∑ i∈suppliers E univ,a i)≤∑ i,a i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>an i)
  have ep : 0≤e := by dsimp [e];linarith only [cap,bound univ]
  let A:=withDummy a d
  let B:=withDummy b e
  have mass : (∑ i,A i)=∑ j,B j := by rw [extended_sum,extended_sum];dsimp [e];ring
  have hx (T : Finset (Unit⊕J)) : (∑ j∈T,B j)≤∑ i∈suppliers (extendedRel E) T,A i := by
    by_cases empty : T=∅
    · simp [empty,suppliers]
    by_cases dummy : Sum.inl ()∈T
    · have allN : suppliers (extendedRel E) T=univ := by
        ext i;simp only [suppliers,mem_filter,mem_univ,true_and,iff_true]
        exact ⟨_,dummy,by cases i <;> trivial⟩
      rw [allN,mass]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>extended_nonnegative bn ep j)
    · have left : T.toLeft=∅ := by ext t;cases t;simpa using dummy
      have right : T.toRight.Nonempty := by
        obtain ⟨j,hj⟩:=nonempty_iff_ne_empty.mpr empty
        cases j with
        | inl t => cases t;contradiction
        | inr j => exact ⟨j,by simpa using hj⟩
      have eqN : suppliers (extendedRel E) T=(univ : Finset Unit).disjSum (suppliers E T.toRight) := by
        ext i;cases i with
        | inl t =>
          simp only [suppliers,mem_filter,mem_univ,true_and,inl_mem_disjSum,mem_univ,iff_true]
          obtain ⟨j,hj⟩:=right
          exact ⟨.inr j,by simpa using hj,trivial⟩
        | inr i =>
          simp only [suppliers,mem_filter,mem_univ,true_and,inr_mem_disjSum,mem_filter,mem_univ,true_and]
          constructor
          · rintro ⟨j,hj,h⟩
            cases j with
            | inl t => cases t;contradiction
            | inr j => exact ⟨j,by simpa using hj,h⟩
          · rintro ⟨j,hj,h⟩;exact ⟨.inr j,by simpa using hj,h⟩
      rw [sum_sum_eq_sum_toLeft_add_sum_toRight, left, eqN, sum_disjSum]
      simp only [sum_empty,zero_add,Finset.sum_const,Finset.card_univ,Fintype.card_unit,nsmul_eq_mul,Nat.cast_one,one_mul,A,B,withDummy]
      simp only [card_empty,Nat.cast_zero,zero_mul,zero_add]
      linarith only [bound T.toRight]
  obtain ⟨v,hv,col⟩:=real_hall (extendedRel E) A B (extended_nonnegative an dn)
    (fun i=>⟨.inl (),by cases i <;> trivial⟩) mass hx
  let u (z : I×J):=v (.inr z.1,.inr z.2)
  have rows (i : I) := hv.2.1 (.inr i)
  have cols (j : J) := col (.inr j)
  have roweq (i : I) : v (.inr i,.inl ())+(∑ j,u (i,j))=a i := by
    simpa [Fintype.sum_sum_type,u,A,withDummy] using rows i
  have coleq (j : J) : v (.inl (),.inr j)+incoming u j=b j := by
    simpa [incoming,Fintype.sum_sum_type,u,B,withDummy] using cols j
  refine ⟨u,fun z=>(hv.1 _).1,fun i=>by linarith only [roweq i,(hv.1 (.inr i,.inl ())).1],
    fun j=>by linarith only [coleq j,(hv.1 (.inl (),.inr j)).1],fun i j miss=>hv.2.2 _ miss,?_⟩
  have dummyrow : v (.inl (),.inl ())+(∑ j,v (.inl (),.inr j))=d := by
    simpa [Fintype.sum_sum_type,A,withDummy] using hv.2.1 (.inl ())
  have colsum : (∑ j,(v (.inl (),.inr j)+incoming u j))=∑ j,b j := sum_congr rfl (fun j _=>coleq j)
  rw [sum_add_distrib] at colsum
  linarith only [colsum,dummyrow,(hv.1 (.inl (),.inl ())).1]
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.extended_sum
#print axioms SparseHalfSuite.Transport.extended_nonnegative
#print axioms SparseHalfSuite.Transport.deficit_transport

