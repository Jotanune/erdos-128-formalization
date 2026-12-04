import Main_ForestDirectDecode
namespace SparseHalfSuite.Cuts.DirectPanels
open Forest

def splitRecord (b : OuterRecord) (j : Fin 4) : OuterRecord × OuterRecord :=
  match j with
  | 0 => let m := (b.xl+b.xh)/2; ({b with xh:=m},{b with xl:=m})
  | 1 => let m := (b.zl+b.zh)/2; ({b with zh:=m},{b with zl:=m})
  | 2 => let m := (b.il+b.ih)/2; ({b with ih:=m},{b with il:=m})
  | 3 => let m := (b.ll+b.lh)/2; ({b with lh:=m},{b with ll:=m})

theorem split_record_covers (b : OuterRecord) (j : Fin 4) {p : Point} (hit : InBox p b.box) :
    InBox p (splitRecord b j).1.box ∨ InBox p (splitRecord b j).2.box := by
  let m := (b.box.lower j+b.box.upper j)/2
  have extBox {u v : Box} (hl : u.lower=v.lower) (hh : u.upper=v.upper) : u=v := by
    cases u; cases v; congr
  have ends : (splitRecord b j).1.box=leftBox b.box j m ∧
      (splitRecord b j).2.box=rightBox b.box j m := by
    fin_cases j <;> constructor <;> apply extBox <;> funext i <;> fin_cases i <;> rfl
  rw [ends.1,ends.2]
  by_cases side : p j ≤ (m:ℝ)
  · left; intro i; by_cases eq : i=j
    · subst i; exact ⟨(hit j).1,by simpa [leftBox] using side⟩
    · simpa [leftBox,Function.update_of_ne eq] using hit i
  · right; intro i; by_cases eq : i=j
    · subst i; exact ⟨by simpa [rightBox] using le_of_not_ge side,(hit j).2⟩
    · simpa [rightBox,Function.update_of_ne eq] using hit i

inductive PanelTree where
  | leaf (r : DirectRow)
  | split (j : Fin 4) (left right : PanelTree)

def PanelTree.check : PanelTree → OuterRecord → Bool
  | .leaf r,b => decide (r.region=b) && r.check
  | .split j left right,b =>
    left.check (splitRecord b j).1 && right.check (splitRecord b j).2

theorem split_panel_terminal (tree : PanelTree) (b : OuterRecord) (ok : tree.check b=true)
    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : JointBox (T:ℝ) b.box := by
  induction tree generalizing b with
  | leaf r =>
    obtain ⟨same,good⟩ : r.region=b ∧ r.check=true := by simpa [PanelTree.check] using ok
    rw [←same]
    exact direct_panel_terminal r.region r.panel r.moment r.pieces good lo hi
  | split j l r il ir =>
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp ok
    intro x z i L point outer pure
    rcases split_record_covers b j point with a|a
    · exact il _ left x z i L a outer pure
    · exact ir _ right x z i L a outer pure
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.split_record_covers
#print axioms SparseHalfSuite.Cuts.DirectPanels.split_panel_terminal
