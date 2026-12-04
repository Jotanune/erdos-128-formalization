import Main_ForestPureThreshold
import Main_ForestMixedReader
namespace SparseHalfSuite.Cuts
open Forest
noncomputable section

inductive PureTree where
  | leaf
  | shore (left right : PureTree)
  | energy (left right : PureTree)
deriving Repr

def OuterRecord.shoreMid (b : OuterRecord) := (b.xl+b.xh)/2
def OuterRecord.energyMid (b : OuterRecord) := (b.zl+b.zh)/2

def PureTree.check (tr : PureTree) (b : OuterRecord) : Bool :=
  match tr with
  | .leaf => b.pureBand bandBottom bandTop
  | .shore l r => l.check {b with xh:=b.shoreMid} && r.check {b with xl:=b.shoreMid}
  | .energy l r => l.check {b with zh:=b.energyMid} && r.check {b with zl:=b.energyMid}

theorem split_pure_shore (b : OuterRecord) {p : Point} (point : InBox p b.box) :
    InBox p ({b with xh:=b.shoreMid}:OuterRecord).box ∨ InBox p ({b with xl:=b.shoreMid}:OuterRecord).box := by
  by_cases cut : p 0≤(b.shoreMid:ℝ)
  · left;intro j;fin_cases j
    · exact ⟨(point 0).1,cut⟩
    all_goals first | exact point 1 | exact point 2 | exact point 3
  · right;intro j;fin_cases j
    · exact ⟨(lt_of_not_ge cut).le,(point 0).2⟩
    all_goals first | exact point 1 | exact point 2 | exact point 3

theorem split_pure_energy (b : OuterRecord) {p : Point} (point : InBox p b.box) :
    InBox p ({b with zh:=b.energyMid}:OuterRecord).box ∨ InBox p ({b with zl:=b.energyMid}:OuterRecord).box := by
  by_cases cut : p 1≤(b.energyMid:ℝ)
  · left;intro j;fin_cases j
    · exact point 0
    · exact ⟨(point 1).1,cut⟩
    all_goals first | exact point 1 | exact point 2 | exact point 3
  · right;intro j;fin_cases j
    · exact point 0
    · exact ⟨(lt_of_not_ge cut).le,(point 1).2⟩
    all_goals first | exact point 1 | exact point 2 | exact point 3

theorem pure_subdivision_sound (tr : PureTree) (b : OuterRecord) (check : tr.check b=true)
    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : MixedBox T b.box := by
  induction tr generalizing b with
  | leaf =>
    intro x z i L point phys pure _
    exact False.elim (pure_record_excludes b T (pure_band_sound b lo hi check) point phys pure)
  | shore l r left right =>
    simp only [PureTree.check,Bool.and_eq_true] at check
    obtain ⟨hl,hr⟩:=check
    intro x z i L point phys pure neigh
    rcases split_pure_shore b point with h|h
    · exact left _ hl x z i L h phys pure neigh
    · exact right _ hr x z i L h phys pure neigh
  | energy l r left right =>
    simp only [PureTree.check,Bool.and_eq_true] at check
    obtain ⟨hl,hr⟩:=check
    intro x z i L point phys pure neigh
    rcases split_pure_energy b point with h|h
    · exact left _ hl x z i L h phys pure neigh
    · exact right _ hr x z i L h phys pure neigh
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.split_pure_shore
#print axioms SparseHalfSuite.Cuts.split_pure_energy
#print axioms SparseHalfSuite.Cuts.pure_subdivision_sound
