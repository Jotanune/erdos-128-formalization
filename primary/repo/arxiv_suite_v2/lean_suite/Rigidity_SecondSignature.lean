import Rigidity_SecondHubBudget
import Rigidity_SecondWitnessIndex
import Rigidity_KonigSignatures
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.SecondOccurrence
open Minimum PathStructure DegreeReduction Transport
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

theorem opposite_rows (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 12→I} {φ : I→Fin 25} (m : PatternMap E t φ)
    (w : V I) (law : capacities w) (positive : ∀ x,0<w x) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3)
    (none : ∀ i x y,φ x=left i → φ y=right i → ¬E x y)
    (both : ∀ s,HasMiddleEdge E φ s) (z₀ : Fibre φ 20) :
    ∃ (q : Bool→Bool→I) (h : Bool→I) (b₀ b₁ : Bool),
      (∀ e s,φ (q e s)=endLabel e s) ∧ (∀ e,E (q e false) (q e true)) ∧ (∀ z,φ (h z)=20) ∧
      ∀ e s z,E (h z) (q e s) ↔ s=phase b₀ b₁ e z := by
  classical
  have witnesses:=both
  choose x y edge using witnesses
  let c (z : Fibre φ 20):=w z.val
  let sig (s : Bool) (z : Fibre φ 20):=decide (E z.val (x s).val)
  have prices:=hub_half_blocks sy tf m w law positive reg high none both z₀
  have blocks:=centre_block sy tf m w law positive reg high none
  have half (s : Bool) : (∑ z with sig s z=true,c z)=(∑ z,c z)/2 := by
    have bill:=half_centre_row (blocks s) z₀ (prices s) (x s) ⟨y s,edge s⟩
    simpa only [sig,c,decide_eq_true_eq,seenFibre,mem_filter,mem_univ,true_and] using bill
  have either (s : Bool) (z : Fibre φ 20) : E z.val (y s).val ↔ ¬E z.val (x s).val := by
    have blk:=blocks s
    have bi:=(block_price blk (both s) z₀).2 (prices s)
    have side:=maximum_sides (fun (i : Fibre φ (centralL s)) (j : Fibre φ (centralR s))=>E i.val j.val)
      _ _ blk.positiveL blk.positiveR bi _ _ (blk.anti z) (blk.maximum z)
    constructor
    · intro hy hx;exact tf z.val (x s).val (y s).val hx (edge s) (sy hy)
    · intro hx;rcases side with ⟨full,_⟩|⟨full,_⟩
      · have mem : x s∈seenFibre E φ z.val (centralL s):=full.symm ▸ mem_univ _
        exact False.elim (hx (mem_filter.mp mem).2)
      · have mem : y s∈seenFibre E φ z.val (centralR s):=full.symm ▸ mem_univ _
        exact (mem_filter.mp mem).2
  obtain ⟨z₁,op₀,op₁⟩:=opposite_signatures c (fun z=>positive _) (sig false) (sig true) (half false) (half true) z₀
  let q (e side : Bool) := if side then (y e).val else (x e).val
  let h (z : Bool) : Fibre φ 20:=if z then z₁ else z₀
  let bits (e : Bool):= !(sig e z₀)
  have changeBit (e : Bool) : sig e z₁= !(sig e z₀) := by cases e <;> assumption
  have phaseBit (e z : Bool) : (sig e (h z))= !(phase (bits false) (bits true) e z) := by
    cases z
    · cases e <;> simp [h,phase,bits]
    · cases e <;> simp [h,phase,bits,changeBit]
  refine ⟨q,fun z=>(h z).val,bits false,bits true,?_,edge,fun z=>(h z).property,?_⟩
  · intro e s;cases s
    · exact (x e).property
    · exact (y e).property
  · intro e s z
    have left : E (h z).val (x e).val ↔ phase (bits false) (bits true) e z=false := by
      calc
        _ ↔ sig e (h z)=true := by simp [sig]
        _ ↔ _ := by rw [phaseBit];cases phase (bits false) (bits true) e z <;> decide
    cases s
    · exact left.trans eq_comm
    · change E (h z).val (y e).val ↔ _
      rw [either,left];cases phase (bits false) (bits true) e z <;> decide
end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.opposite_rows

