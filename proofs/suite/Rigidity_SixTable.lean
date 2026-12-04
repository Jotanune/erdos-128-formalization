import Rigidity_SixAnchor
open Finset
namespace SparseHalfSuite.Graphon.SixCycle
open Minimum PathStructure DegreeReduction
def tailTable (a b c d e f : Bool) : Fin 6→Fin 6→Bool:=![
  ![false,true,false,false,false,true],![true,false,true,false,false,false],
  ![false,true,false,a,b,c],![false,false,a,false,d,e],
  ![false,false,b,d,false,f],![true,false,c,e,f,false]]

def align (s : Bool) : Equiv.Perm (Fin 6):=if s then Equiv.swap 3 4 else Equiv.refl _
def hexChart (A : Fin 6→Fin 6→Bool) (s : Bool) : Prop:=∀ i j,j∈Hexagon.near i ↔ A (align s i) (align s j)=true
instance (A s) : Decidable (hexChart A s):=by unfold hexChart;infer_instance
theorem six_comparisons : ∀ a b c d e f : Bool,
    (∀ i,(univ.filter (fun j=>tailTable a b c d e f i j=true)).card=2) →
    ∃ s : Bool,hexChart (tailTable a b c d e f) s := by decide +kernel

theorem read_tail {E : Fin 6→Fin 6→Prop} [DecidableRel E] (sy : Symmetric E) (irr : Irreflexive E)
    (r₀ : ∀ i,E 0 i ↔ i=1 ∨ i=5) (r₁ : ∀ i,E 1 i ↔ i=0 ∨ i=2) :
    ∃ a b c d e f : Bool,∀ i j,tailTable a b c d e f i j=true ↔ E i j := by
  refine ⟨decide (E 2 3),decide (E 2 4),decide (E 2 5),decide (E 3 4),decide (E 3 5),decide (E 4 5),?_⟩
  have reverse (i j) : E i j ↔ E j i:=⟨fun h=>sy h,fun h=>sy h⟩
  intro i j;fin_cases i <;> fin_cases j
  · change false=true ↔ E 0 0;exact ⟨fun h=>by contradiction,fun h=>False.elim (irr _ h)⟩
  · change true=true ↔ E 0 1;apply Iff.trans _ (r₀ 1).symm;decide
  · change false=true ↔ E 0 2;apply Iff.trans _ (r₀ 2).symm;decide
  · change false=true ↔ E 0 3;apply Iff.trans _ (r₀ 3).symm;decide
  · change false=true ↔ E 0 4;apply Iff.trans _ (r₀ 4).symm;decide
  · change true=true ↔ E 0 5;apply Iff.trans _ (r₀ 5).symm;decide
  · change true=true ↔ E 1 0;apply Iff.trans _ ((r₀ 1).symm.trans (reverse 0 1));decide
  · change false=true ↔ E 1 1;exact ⟨fun h=>by contradiction,fun h=>False.elim (irr _ h)⟩
  · change true=true ↔ E 1 2;apply Iff.trans _ (r₁ 2).symm;decide
  · change false=true ↔ E 1 3;apply Iff.trans _ (r₁ 3).symm;decide
  · change false=true ↔ E 1 4;apply Iff.trans _ (r₁ 4).symm;decide
  · change false=true ↔ E 1 5;apply Iff.trans _ (r₁ 5).symm;decide
  · change false=true ↔ E 2 0;apply Iff.trans _ ((r₀ 2).symm.trans (reverse 0 2));decide
  · change true=true ↔ E 2 1;apply Iff.trans _ ((r₁ 2).symm.trans (reverse 1 2));decide
  · change false=true ↔ E 2 2;exact ⟨fun h=>by contradiction,fun h=>False.elim (irr _ h)⟩
  · change decide (E 2 3)=true ↔ E 2 3;rw [decide_eq_true_eq]
  · change decide (E 2 4)=true ↔ E 2 4;rw [decide_eq_true_eq]
  · change decide (E 2 5)=true ↔ E 2 5;rw [decide_eq_true_eq]
  · change false=true ↔ E 3 0;apply Iff.trans _ ((r₀ 3).symm.trans (reverse 0 3));decide
  · change false=true ↔ E 3 1;apply Iff.trans _ ((r₁ 3).symm.trans (reverse 1 3));decide
  · change decide (E 2 3)=true ↔ E 3 2;rw [decide_eq_true_eq];exact reverse 2 3
  · change false=true ↔ E 3 3;exact ⟨fun h=>by contradiction,fun h=>False.elim (irr _ h)⟩
  · change decide (E 3 4)=true ↔ E 3 4;rw [decide_eq_true_eq]
  · change decide (E 3 5)=true ↔ E 3 5;rw [decide_eq_true_eq]
  · change false=true ↔ E 4 0;apply Iff.trans _ ((r₀ 4).symm.trans (reverse 0 4));decide
  · change false=true ↔ E 4 1;apply Iff.trans _ ((r₁ 4).symm.trans (reverse 1 4));decide
  · change decide (E 2 4)=true ↔ E 4 2;rw [decide_eq_true_eq];exact reverse 2 4
  · change decide (E 3 4)=true ↔ E 4 3;rw [decide_eq_true_eq];exact reverse 3 4
  · change false=true ↔ E 4 4;exact ⟨fun h=>by contradiction,fun h=>False.elim (irr _ h)⟩
  · change decide (E 4 5)=true ↔ E 4 5;rw [decide_eq_true_eq]
  · change true=true ↔ E 5 0;apply Iff.trans _ ((r₀ 5).symm.trans (reverse 0 5));decide
  · change false=true ↔ E 5 1;apply Iff.trans _ ((r₁ 5).symm.trans (reverse 1 5));decide
  · change decide (E 2 5)=true ↔ E 5 2;rw [decide_eq_true_eq];exact reverse 2 5
  · change decide (E 3 5)=true ↔ E 5 3;rw [decide_eq_true_eq];exact reverse 3 5
  · change decide (E 4 5)=true ↔ E 5 4;rw [decide_eq_true_eq];exact reverse 4 5
  · change false=true ↔ E 5 5;exact ⟨fun h=>by contradiction,fun h=>False.elim (irr _ h)⟩
end SparseHalfSuite.Graphon.SixCycle
#print axioms SparseHalfSuite.Graphon.SixCycle.six_comparisons
#print axioms SparseHalfSuite.Graphon.SixCycle.read_tail
