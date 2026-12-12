import ThirdVegaSpokes
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Crown
open Vega Border Minimum PathStructure Regular DegreeReduction Cuts
noncomputable section
variable {n : ℕ}


namespace Small
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
variable {w : V S}

theorem Blocked.last (h : Blocked w) (bmrs : OrdinaryAndrasfai)
    (least1 : w (s 2)≤w (s 1)) (least3 : w (s 2)≤w (s 3)) : False := by
  let t:=1/2-initial w
  have pos : 0≤t:=by
    unfold t initial
    linarith only [h.apex_small,h.pentagon bmrs 0,h.pentagon bmrs 2,h.pentagon bmrs 4]
  have fit : t≤w (s 2):=by
    unfold t
    linarith only [h.missing bmrs,h.shadows bmrs 1,h.shadows bmrs 3]
  have thin : t≤1/18 := by
    unfold t
    linarith only [h.missing bmrs,least1,least3,h.shadows bmrs 2]
  have good:=purchasable h.wt.law pos fit (sub_add_cancel _ _)
  have pay:=h.bound.trans (beta_le h.wt.law good)
  rw [purchase_cost] at pay
  have uu:=mul_le_mul (h.pentagon bmrs 0).le (h.pentagon bmrs 4).le
    (h.wt.law.1 _) (by norm_num)
  have atp:=mul_le_mul h.apex_small thin pos (by norm_num)
  linarith only [pay,uu,atp]

theorem eleven (h : Weighted w) (bmrs : OrdinaryAndrasfai) (gone : w r₀=0)
    (dead : w y=0) : beta (graph 0) w<1/50 := by
  by_contra! no
  have bad : Blocked w:=⟨h,gone,dead,no⟩
  obtain ⟨i,_,least⟩:=exists_min_image univ (fun j=>w (s j)) univ_nonempty
  exact (bad.rotate i).last bmrs (least (i+4) (mem_univ _)) (least (i+1) (mem_univ _))

theorem index_two (h : Weighted w) (bmrs : OrdinaryAndrasfai) : beta (graph 0) w<1/50 := by
  rcases (h.law.1 r₀).eq_or_lt with empty|positive
  · rcases (h.law.1 y).eq_or_lt with dead|high
    · exact eleven h bmrs empty.symm dead.symm
    obtain ⟨v,e⟩:=switch h turn turn_ok (by simp) (right_live h high)
    exact e.trans_lt (twelve v bmrs h.setup.first empty.symm)
  rcases (h.law.1 y).eq_or_lt with dead|high
  · exact twelve h bmrs positive dead.symm
  exact thirteen h bmrs positive high
end Small

/-- The non-strict minimum-degree Vega theorem, for every index,
either optional deletion and every real probability vector. -/
theorem weighted_vega {w : V (Site n)} (h : Weighted w) (bmrs : OrdinaryAndrasfai) :
    beta (graph n) w<1/50 := by
  cases n with
  | zero=> exact Small.index_two h bmrs
  | succ k=>exact h.high_index (by omega) bmrs

end
end SparseHalfSuite.Graphon.Third.Crown
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.Blocked.last
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.eleven
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.index_two
#print axioms SparseHalfSuite.Graphon.Third.Crown.weighted_vega
