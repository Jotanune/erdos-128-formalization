import Inertia_PetersenQuotient
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck PathStructure PentagonGluing
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

/-- Orient each interface once, complete it, and transpose that same choice
on the reverse orientation. This preserves symmetry even when the local
completion of a panel is highly nonunique. -/
theorem complete_panels {A : M (I×Fin 10)} (sy : symm A) (rel : Symmetric E) (ir : Irreflexive E)
    (diag : ∀ i s t,A (i,s) (i,t)=realMatrix Petersen.adjacent s t)
    (off : ∀ i j,i≠j → ¬E i j → ∀ s t,A (i,s) (j,t)=0)
    (cover : ∀ i j,E i j → ∃ C,CubicPanel C ∧ ∀ s t,A (i,s) (j,t)≤panelMatrix C s t) :
    ∃ B,Completed B E ∧ ∀ x y,A x y≤B x y := by
  classical
  let order := Fintype.equivFin I
  choose D prop using fun (i j : I)=>show ∃ C,E i j → CubicPanel C ∧ ∀ s t,A (i,s) (j,t)≤panelMatrix C s t from by
    by_cases h : E i j
    · obtain ⟨C,c,up⟩:=cover i j h;exact ⟨C,fun _=>⟨c,up⟩⟩
    · exact ⟨fun _ _=>false,fun e=>(h e).elim⟩
  let P i j := if order i<order j then D i j else fun s t=>D j i t s
  have swap {i j : I} (ne : i≠j) (s t : Fin 10) : P i j s t=P j i t s := by
    rcases lt_or_gt_of_ne (show order i≠order j from fun h=>ne (order.injective h)) with l|r
    · simp [P,l,not_lt.mpr l.le]
    · simp [P,r,not_lt.mpr r.le]
  have ok i j (e : E i j) : CubicPanel (P i j) := by
    by_cases h : order i<order j
    · simpa only [P,if_pos h] using (prop i j e).1
    · simpa only [P,if_neg h] using cubic_transpose (prop j i (rel e)).1
  have dominates i j (e : E i j) s t : A (i,s) (j,t)≤panelMatrix (P i j) s t := by
    by_cases h : order i<order j
    · simpa only [P,if_pos h] using (prop i j e).2 s t
    · rw [sy];simpa only [P,if_neg h] using (prop j i (rel e)).2 t s
  let B (x y : I×Fin 10) := if x.1=y.1 then A x y else if E x.1 y.1 then panelMatrix (P x.1 y.1) x.2 y.2 else 0
  refine ⟨B,⟨?_,?_,?_,?_⟩,?_⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩
    by_cases eq : i=j
    · subst j;simpa only [B,if_true] using sy (i,s) (i,t)
    · have equiv : E i j ↔ E j i := ⟨fun h=>rel h,fun h=>rel h⟩
      simp only [B,if_neg eq,if_neg (Ne.symm eq),equiv,panelMatrix,panelBits,swap eq s t]
  · intro i s t;simpa only [B,if_true] using diag i s t
  · intro i j e;have ne : i≠j := fun eq=>ir j (eq ▸ e)
    exact ⟨P i j,ok i j e,fun s t=>by simp [B,ne,e]⟩
  · intro i j ne miss s t;simp [B,ne,miss]
  · rintro ⟨i,s⟩ ⟨j,t⟩
    by_cases eq : i=j
    · simp [B,eq]
    · by_cases edge : E i j
      · simpa [B,eq,edge] using dominates i j edge s t
      · simp [B,eq,edge,off i j eq edge]

theorem composed_centered (table : CubicPanelCensus) {A : M (I×Fin 10)} (sy : symm A)
    (rel : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (diag : ∀ i s t,A (i,s) (i,t)=realMatrix Petersen.adjacent s t)
    (off : ∀ i j,i≠j → ¬E i j → ∀ s t,A (i,s) (j,t)=0)
    (cover : ∀ i j,E i j → ∃ C,CubicPanel C ∧ ∀ s t,A (i,s) (j,t)≤panelMatrix C s t)
    {p : V I} (hp : capacities p) :
    ∃ g : I→V (Fin 10),(∀ i,Five (g i)) ∧ capacities (fun _ : Bool=>(1/2:ℝ)) ∧
       Centered A (pieceWeight p) (fun _ : Bool=>1/2) (oriented p g) := by
  obtain ⟨B,model,up⟩ := complete_panels sy rel ir diag off cover
  obtain ⟨g,five,prob,physical,mean,paid⟩:=completed_centered table rel ir tf model hp
  refine ⟨g,five,prob,physical,mean,le_trans ?_ paid⟩
  change (∑ k : Bool,(1/2:ℝ)*energy A (oriented p g k))≤∑ k : Bool,(1/2:ℝ)*energy B (oriented p g k)
  apply sum_le_sum;intro k _
  apply mul_le_mul_of_nonneg_left _ (prob.1 k)
  change form A (oriented p g k) (oriented p g k)/2≤form B (oriented p g k) (oriented p g k)/2
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold form row
  apply sum_le_sum;intro x _
  apply mul_le_mul_of_nonneg_left _ ((physical k).1 x).1
  exact sum_le_sum (fun y _=>mul_le_mul_of_nonneg_right (up x y) ((physical k).1 y).1)
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.complete_panels
#print axioms SparseHalfSuite.PetersenPieces.composed_centered
