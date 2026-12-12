import PetersenCurve.WordLabels
import PetersenCurve.Graph

/- The six labels on the large shore, with their actual masses. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

abbrev Place := Examples.Site 1
abbrev Name := Examples.Label 1
abbrev petersen : SimpleGraph Name := Examples.graph 1 1

variable {i z u : V} {s t : Place}

def Frame.pole (M : Frame G X Y) (s : Place) : Pole G Y :=
  match s.2 with
  | .inl _ => M.axis s.1
  | .inr _ => (M.axis s.1).swap

def Frame.near (M : Frame G X Y) (s : Place) (z : V) := G.Adj (M.pole s).b z
def Frame.site (M : Frame G X Y) (z : V) : Place :=
  if h : ∃ s,M.near s z then Classical.choose h else (0,.inl 0)

theorem Frame.locate (M : Frame G X Y) (h : M.near s z) :
    (M.axis s.1).contains z := by
  rcases s with ⟨k,v|v⟩
  · exact .inr h
  · exact .inl h

theorem Frame.matching (M : Frame G X Y) (k : Fin 3)
    (h : (M.axis k).contains z) : ∃ s,M.near s z := by
  rcases h with h|h
  · exact ⟨(k,.inr 0),h⟩
  · exact ⟨(k,.inl 0),h⟩

namespace Tight
variable (p : Tight G w X Y (2/5))
include p

theorem unique_label (M : Frame G X Y) (hz : 0<Y z) (hs : M.near s z) (ht : M.near t z) : s=t := by
  have he : s.1=t.1 := by
    by_contra e
    exact p.disjoint _ _ (M.orthogonal _ _ e) hz (M.locate hs) (M.locate ht)
  rcases s with ⟨j,s⟩
  rcases t with ⟨k,t⟩
  change j=k at he
  subst k
  rcases s with a|a <;> rcases t with b|b
  · rw [Subsingleton.elim a b]
  · exact (p.tf z _ _ (G.symm ht) (M.axis j).e hs).elim
  · exact (p.tf z _ _ (G.symm hs) (M.axis j).e ht).elim
  · rw [Subsingleton.elim a b]

theorem selected (M : Frame G X Y) (hz : 0<Y z) : M.near (M.site z) z := by
  have h : ∃ s,M.near s z := by
    rcases p.covering M hz with e|e|e
    · exact M.matching 0 e
    · exact M.matching 1 e
    · exact M.matching 2 e
  rw [Frame.site,dif_pos h]
  exact Classical.choose_spec h

theorem named (M : Frame G X Y) (hz : 0<Y z) (s : Place) :
    M.site z=s ↔ G.Adj (M.pole s).b z := by
  exact ⟨fun h => h ▸ p.selected M hz,p.unique_label M hz (p.selected M hz)⟩

theorem places (M : Frame G X Y) (s : Place) :
    ∑ i,(if M.site i=s then Y i else 0)=1/10 := by
  refine Eq.trans ?_ (p.y_class _ (M.pole s).neg)
  apply sum_congr rfl
  intro i _
  rcases (p.d.right i).eq_or_lt with he|hi
  · simp [←he]
  simp only [p.named M hi s,hit]
  split_ifs <;> ring

theorem col_id (M : Frame G X Y) (hz : 0<Y z) :
    EquivCol G X (M.pole (M.site z)).a z :=
  (p.positive_side _ hz).mp (p.selected M hz)

end Tight
end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.Tight.places

