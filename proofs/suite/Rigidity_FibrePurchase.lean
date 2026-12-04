import Rigidity_FinitePurchases
open Finset R3Spectral
namespace SparseHalfSuite.FiniteRows
open Minimum PathStructure DegreeReduction Pairs
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem selected_fibres (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (tf : TriangleFree E)
    (w : V I) (hw : capacities w) (pos : ∀ i,0<w i) (A r s : Finset I)
    (stable : Independent E A) (maximum : ∀ t,Independent E t → value w t≤value w A)
    (total : value w A=2/5) (low : ∀ i∉A,1/5≤value w (traceRow E A i))
    (ra : r⊆A) (sa : s⊆A) (rm : value w r=1/5) (sm : value w s=1/5)
    (different : r≠s) (apart : s≠A\r) (bad : 1/50≤beta (matrixOf E) w)
    (diagonal : 1/10≤value w (r∩s)) : value w (fibre E A r)+value w (fibre E A s)≤1/5 := by
  let P := fibre E A r
  let Q := fibre E A s
  have info {k : Finset I} {i : I} (h : i∈fibre E A k) : i∉A ∧ traceRow E A i=k := by simpa [fibre] using h
  have dis (k : Finset I) : Disjoint A (fibre E A k) := disjoint_left.mpr fun _ x y=>(info y).1 x
  have pq : Disjoint P Q := disjoint_left.mpr fun _ x y=>different ((info x).2.symm.trans (info y).2)
  have both {i j : I} (x : i∈P) (y : j∈Q) : ¬ E i j := by
    intro e
    have d := (complementary_edge E sy tf w pos A total low (info x).1 (info y).1 e).1
    rw [(info x).2,(info y).2] at d;exact apart d
  have within {k : Finset I} (size : value w k=1/5) : Independent E (fibre E A k) := by
    have nonempty : k.Nonempty := by
      by_contra h;have eq := Finset.not_nonempty_iff_eq_empty.mp h;rw [eq] at size;norm_num [value] at size
    obtain ⟨b,hb⟩ := nonempty
    intro i hi j hj e
    have reach {a} (h : a∈fibre E A k) : E a b := (mem_filter.mp (by rw [(info h).2];exact hb : b∈traceRow E A a)).2
    exact tf i j b e (reach hj) (sy (reach hi))
  have pure : Independent E (P∪Q) := by
    intro i hi j hj e
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · exact within rm _ a _ b e
    · exact both a b e
    · exact both b a (sy e)
    · exact within sm _ a _ b e
  exact exterior_alternative E sy w hw A P Q r s stable maximum pure (fun _ x=>(info x).2) (fun _ x=>(info x).2)
    (dis r) (dis s) pq ra sa total rm sm bad diagonal

theorem finite_pair_bound (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (tf : TriangleFree E)
    (w : V I) (hw : capacities w) (pos : ∀ i,0<w i) (A r s : Finset I)
    (stable : Independent E A) (maximum : ∀ t,Independent E t → value w t≤value w A)
    (total : value w A=2/5) (low : ∀ i∉A,1/5≤value w (traceRow E A i))
    (ra : r⊆A) (sa : s⊆A) (rm : value w r=1/5) (sm : value w s=1/5)
    (different : r≠s) (apart : s≠A\r) (bad : 1/50≤beta (matrixOf E) w) :
    value w (fibre E A r)+value w (fibre E A (A\r))+
       (value w (fibre E A s)+value w (fibre E A (A\s)))≤2/5 := by
  let rc := A\r
  let sc := A\s
  have inv (k : Finset I) (incl : k⊆A) : A\(A\k)=k := by ext i;simp;tauto
  have complementMass (k : Finset I) (incl : k⊆A) (m : value w k=1/5) : value w (A\k)=1/5 := by
    have e := sum_sdiff incl (f:=w);unfold value at *;linarith
  have rcMass := complementMass r ra rm
  have scMass := complementMass s sa sm
  have dr : rc≠sc := by intro h;have e := congrArg (fun k : Finset I=>A\k) h;dsimp only [rc,sc] at e;rw [inv r ra,inv s sa] at e;exact different e
  have ds : r≠sc := by intro h;have e := congrArg (fun k : Finset I=>A\k) h;dsimp only [sc] at e;rw [inv s sa] at e;exact apart e.symm
  have complementary : A\rc=r := inv r ra
  have diag : rc∩sc=A\(r∪s) := by ext i;simp [rc,sc];tauto
  have off : r∩sc=r\s := by ext i;simp [sc];have := @ra i;tauto
  have opp : rc∩s=s\r := by ext i;simp [rc];have := @sa i;tauto
  have cells := trace_cells w ra sa total rm sm
  have bound := selected_fibres E sy tf w hw pos A
  by_cases big : 1/10≤value w (r∩s)
  · have one := bound r s stable maximum total low ra sa rm sm different apart bad big
    have two := bound rc sc stable maximum total low sdiff_subset sdiff_subset rcMass scMass dr
      (by rw [complementary];exact Ne.symm ds) bad (by rw [diag,cells.1];exact big)
    dsimp only [rc,sc] at two;linarith only [one,two]
  · have base : 1/10≤value w (r\s) := by linarith only [cells.2.2,lt_of_not_ge big]
    have one := bound r sc stable maximum total low ra sdiff_subset rm scMass ds (Ne.symm dr) bad (by rwa [off])
    have two := bound rc s stable maximum total low sdiff_subset sa rcMass sm (Ne.symm apart)
      (by rw [complementary];exact Ne.symm different) bad (by rwa [opp,←cells.2.1])
    dsimp only [rc,sc] at one two;linarith only [one,two]
end
end SparseHalfSuite.FiniteRows
#print axioms SparseHalfSuite.FiniteRows.selected_fibres
#print axioms SparseHalfSuite.FiniteRows.finite_pair_bound
