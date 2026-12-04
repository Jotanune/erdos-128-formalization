import Rigidity_SecondSignature
import Rigidity_SecondColourCost
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.SecondOccurrence
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} {E : I→I→Prop}

def represented (t : Fin 12→I) (q : Bool→Bool→I) (h : Bool→I) : Site→I
  | .inl r=>t (rootIndex r)
  | .inr (.inl p)=>q p.1 p.2
  | .inr (.inr z)=>h z

theorem chart_in_graph (sy : Symmetric E) (ir : Irreflexive E) {t : Fin 12→I} {φ : I→Fin 25} (m : PatternMap E t φ)
    {q : Bool→Bool→I} {h : Bool→I} {b₀ b₁ : Bool}
    (loc : ∀ e s,φ (q e s)=endLabel e s) (edges : ∀ e,E (q e false) (q e true))
    (hubs : ∀ z,φ (h z)=20) (bits : ∀ e s z,E (h z) (q e s) ↔ s=phase b₀ b₁ e z)
    (i j : Site) : incidence b₀ b₁ i j=true ↔ E (represented t q h i) (represented t q h j) := by
  let v:=represented t q h
  have tag (j : Site) : φ (v j)=siteLabel j := by
    rcases j with r|⟨e,s⟩|z
    · exact m.rooted _
    · exact loc _ _
    · exact hubs _
  have root (r : Fin 6) (j : Site) : decide (rootIndex r∈pattern (siteLabel j))=true ↔ E (t (rootIndex r)) (v j) := by
    rw [←tag,decide_eq_true_eq];exact m.trace _ _
  have active (e s f u : Bool) : ((e==f)&&(s != u))=true ↔ E (q e s) (q f u) := by
    by_cases same : e=f
    · subst f;cases s <;> cases u <;> simp only [beq_self_eq_true,Bool.true_and] <;> first
      | exact ⟨fun _=>edges _,fun _=>rfl⟩
      | exact ⟨fun _=>sy (edges _),fun _=>rfl⟩
      | exact ⟨fun h=>by contradiction,fun h=>False.elim (ir _ h)⟩
    · have off : ¬E (q e s) (q f u) := by
        intro edge;have dis:=m.edge _ _ edge;rw [loc,loc] at dis;exact distinct_pairs _ _ _ _ same dis
      simp [same,off]
  cases i with
  | inl r => cases j with
    | inl k=>exact root r (.inl k)
    | inr k=>cases k <;> exact root r _
  | inr i =>
    cases j with
    | inl r =>
      have rev:= (root r (.inr i)).trans ⟨fun e=>sy e,fun e=>sy e⟩
      cases i <;> exact rev
    | inr j =>
      rcases i with ⟨e,s⟩|z <;> rcases j with ⟨f,u⟩|k
      · exact active e s f u
      · change (s==phase b₀ b₁ e k)=true ↔ _
        rw [beq_iff_eq];exact (bits e s k).symm.trans ⟨fun h=>sy h,fun h=>sy h⟩
      · change (u==phase b₀ b₁ f z)=true ↔ _
        rw [beq_iff_eq];exact (bits f u z).symm
      · have off : ¬E (h z) (h k) := by
          intro edge;have dis:=m.edge _ _ edge;rw [hubs,hubs] at dis;exact distinct_sites _ dis
        exact ⟨fun t=>by contradiction,fun e=>False.elim (off e)⟩

theorem residual_cost (g : WindowGraph) (w : V g.Sites) (law : capacities w) (positive : ∀ x,0<w x)
    (reg : ∀ i,row (matrixOf g.rel) w i=1/3) (high : ∀ U : Finset g.Sites,Independent g.rel U → value w U≤1/3)
    {t : Fin 12→g.Sites} {φ : g.Sites→Fin 25} (m : PatternMap g.rel t φ)
    (lab : ∀ i j,j∈near i ↔ g.rel (t i) (t j))
    (none : ∀ i x y,φ x=left i → φ y=right i → ¬g.rel x y) : beta (matrixOf g.rel) w≤23/1152 := by
  classical
  by_cases both : ∀ s,HasMiddleEdge g.rel φ s
  · obtain ⟨z,hz⟩:=hub_occurs m (exact_degree_maximal g.sym g.loopless g.tri w positive reg high) lab
    obtain ⟨q,h,b₀,b₁,loc,edge,hubs,bits⟩:=opposite_rows g.sym g.tri m w law positive reg high none both ⟨z,hz⟩
    let tour (i : Fin 12):=represented t q h (chart b₀ b₁ i)
    apply ChvatalModel.Supports.induced_cost g.sym g.tri tour _ w law positive reg
    exact fun i j=>((exact_charts b₀ b₁) i j).trans (chart_in_graph g.sym g.loopless m loc edge hubs bits _ _)
  · push_neg at both;obtain ⟨s,fail⟩:=both
    have barred (x y : g.Sites) (hx : φ x=centralL s) (hy : φ y=centralR s) : ¬g.rel x y :=
      fun e=>fail ⟨⟨x,hx⟩,⟨y,hy⟩,e⟩
    apply (SecondOccurrence.physical_colour g w law positive reg high m none _).trans (by norm_num : (1:ℝ)/54≤23/1152)
    cases s
    · exact Or.inr barred
    · exact Or.inl barred
end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.chart_in_graph
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.residual_cost

