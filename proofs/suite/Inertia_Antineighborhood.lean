import Inertia_PairedShore
open R3Spectral
namespace SparseHalfSuite.PathStructure
noncomputable section

theorem antineighborhood_four {I : Type} [Fintype I] (E : I→I→Prop) [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (v : I)
    (w : V I) (hw : capacities w) (external : PairedBound)
    (bad : 1/50<beta (fun i j=>if E i j then 1 else 0) w) :
    ∃ a b c d : {i : I // i≠v ∧ ¬E v i},
      a≠c ∧ a≠d ∧ b≠d ∧ E a.val b.val ∧ E b.val c.val ∧ E c.val d.val ∧
      ¬E a.val c.val ∧ ¬E a.val d.val ∧ ¬E b.val d.val := by
  let X : Set I := E v
  have stable : ∀ i∈X,∀ j∈X,¬E i j := fun i hi j hj ij=>tf v i j hi ij (sy hj)
  obtain ⟨a,b,c,d,ac,ad,bd,ab,bc,cd,nac,nad,nbd⟩ :=
    remaining_contains_path E X sy ir tf stable w hw external bad
  have away (i j : Remaining X) (edge : E i.val j.val) : i.val≠v :=
    fun h=>j.property (show E v j.val from h ▸ edge)
  let lift (i : Remaining X) (h : i.val≠v) : {i : I // i≠v ∧ ¬E v i} := ⟨i.val,h,i.property⟩
  refine ⟨lift a (away a b ab),lift b (away b c bc),lift c (away c d cd),lift d (away d c (sy cd)),
    fun h=>ac (Subtype.ext (congrArg (fun z : {i : I // i≠v ∧ ¬E v i}=>z.val) h)),
    fun h=>ad (Subtype.ext (congrArg (fun z : {i : I // i≠v ∧ ¬E v i}=>z.val) h)),
    fun h=>bd (Subtype.ext (congrArg (fun z : {i : I // i≠v ∧ ¬E v i}=>z.val) h)),ab,bc,cd,nac,nad,nbd⟩
end
end SparseHalfSuite.PathStructure
#print axioms SparseHalfSuite.PathStructure.antineighborhood_four
