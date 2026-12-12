import Rigidity_OccurrenceConnected
import Rigidity_HexagonBound
open Finset
namespace SparseHalfSuite.Graphon.SixCycle
open Minimum PathStructure DegreeReduction
noncomputable section

def basePerm (a b : Fin 6) : Equiv.Perm (Fin 6) :=
  (Equiv.swap 5 (Equiv.swap 1 a b)).trans (Equiv.swap 1 a)
def frame (a b c : Fin 6) : Equiv.Perm (Fin 6) :=
  (Equiv.swap 2 ((basePerm a b).symm c)).trans (basePerm a b)

theorem frame_anchors : ∀ a b c : Fin 6,a≠0 → b≠0 → c≠0 → a≠b → a≠c → b≠c →
  frame a b c 0=0 ∧ frame a b c 1=a ∧ frame a b c 5=b ∧ frame a b c 2=c := by decide +kernel

theorem row_pair {E : Fin 6→Fin 6→Prop} [DecidableRel E] (i : Fin 6)
    (two : (univ.filter (E i)).card=2) : ∃ a b : Fin 6,a≠b ∧ ∀ j,E i j ↔ j=a ∨ j=b := by
  obtain ⟨a,b,ab,eq⟩:=card_eq_two.mp two
  refine ⟨a,b,ab,fun j=>?_⟩
  have sj : j∈univ.filter (E i) ↔ E i j:=by simp
  rw [←sj,eq];simp

theorem anchored {E : Fin 6→Fin 6→Prop} [DecidableRel E] (sy : Symmetric E) (irr : Irreflexive E)
    (tf : TriangleFree E) (reg : ∀ i,(univ.filter (E i)).card=2) :
    ∃ π : Equiv.Perm (Fin 6),(∀ j,E (π 0) (π j) ↔ j=1 ∨ j=5) ∧ (∀ j,E (π 1) (π j) ↔ j=0 ∨ j=2) := by
  obtain ⟨a,b,ab,row⟩:=row_pair 0 (reg 0)
  have ea:=(row a).mpr (Or.inl rfl);have eb:=(row b).mpr (Or.inr rfl)
  have a0 : a≠0:=by rintro rfl;exact irr _ ea
  have b0 : b≠0:=by rintro rfl;exact irr _ eb
  obtain ⟨u,v,ne,pair⟩:=row_pair a (reg a)
  have other : ∃ c : Fin 6,c≠0 ∧ ∀ j,E a j ↔ j=0 ∨ j=c := by
    rcases (pair 0).mp (sy ea) with h|h
    · subst u;exact ⟨v,ne.symm,pair⟩
    · subst v;exact ⟨u,ne,fun j=>(pair j).trans or_comm⟩
  obtain ⟨c,c0,next⟩:=other
  have ec:=(next c).mpr (Or.inr rfl)
  have ac : a≠c:=by rintro rfl;exact irr _ ec
  have bc : b≠c:=by rintro rfl;exact tf 0 a b ea ec (sy eb)
  obtain ⟨e0,e1,e5,e2⟩:=frame_anchors a b c a0 b0 c0 ab ac bc
  let π:=frame a b c
  refine ⟨π,fun j=>?_,fun j=>?_⟩
  · rw [show π 0=0 from e0,row,←show π 1=a from e1,←show π 5=b from e5]
    simp
  · rw [show π 1=a from e1,next]
    exact or_congr ⟨fun h=>π.injective (h.trans e0.symm),fun h=>h ▸ e0⟩
      ⟨fun h=>π.injective (h.trans e2.symm),fun h=>h ▸ e2⟩
end
end SparseHalfSuite.Graphon.SixCycle
#print axioms SparseHalfSuite.Graphon.SixCycle.frame_anchors
#print axioms SparseHalfSuite.Graphon.SixCycle.row_pair
#print axioms SparseHalfSuite.Graphon.SixCycle.anchored
