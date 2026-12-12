import Projection.Ink
import Price.Check

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Universal.Terminal Cover
variable [Fintype V] {s : Slab} {x : Lanes.Term} {k : Small}

/-- Compare the exact signed primitive in the terminal lane, allowing
upward rounding only. No division by a Bernstein factor is required. -/
def column (s : Slab) (x : Lanes.Term) (n : ℕ) (k : Small) :=
  decide (s.panel.hosts=410 ∧ s.support.lo<s.support.hi ∧ 0<k.den ∧ n<s.panel.nodes) &&
    each s.panel.nodes fun j=>each 410 fun i=>
    decide ((if j=n then (k.num:ℤ)*k.vector i else 0)≤(k.den:ℤ)*readCell x j i)

theorem basic (tf : TriangleFree G) (_hw : Normalized w)
    (hs : s.support.lo<s.support.hi) (hr : Holds s.support (density G w))
    (hh : s.panel.hosts=410)
    (h : ∀ j<s.panel.nodes,0 ≤ expect tf w start8 (fun i=>readCell x j i)) :
    0 ≤ Lanes.valueAt s tf w x := by
  apply from_read tf w hh
  let t:=time s (density G w)
  have ht:=coordinate hs hr
  have he : averaged s tf w x = ∑ j ∈ Finset.range s.panel.nodes,
      Nodes.prob (s.panel.nodes-1) t j * expect tf w start8 (fun i=>readCell x j i) := by
    unfold averaged nodeValue
    simp only [plain8,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr (show Finset.range book8.size=Finset.range 410 from rfl)
    intro i _
    exact mul_left_comm _ _ _
  rw [he]
  exact Finset.sum_nonneg fun j hj=>mul_nonneg (Nodes.nonneg ht.1 ht.2.1 _ _)
    (h j (Finset.mem_range.mp hj))

theorem column_paid (tf : TriangleFree G) (hw : Normalized w)
    (hr : Holds s.support (density G w)) {n : ℕ} (ht : column s x n k=true)
    (hn : 0 ≤ expect tf w start8 (fun i=>k.vector i)) :
    0 ≤ Lanes.valueAt s tf w x := by
  simp only [column,Bool.and_eq_true,decide_eq_true_eq,each_iff] at ht
  obtain ⟨⟨hs,hi,hk,_⟩,hp⟩:=ht
  apply basic tf hw hi hr hs
  intro j hj
  let a : ℝ := if j=n then k.num else 0
  have ha : 0≤a := by unfold a;split_ifs <;> positivity
  have hm : expect tf w start8 (fun i=>a*(k.vector i:ℝ)) ≤
      expect tf w start8 (fun i=>(k.den:ℝ)*readCell x j i) := by
    apply expect_mono tf start8 hw
    intro i hl
    have hu:=hp j hj i (by rw [size8] at hl;exact hl)
    unfold a
    by_cases he:j=n
    · rw [if_pos he] at hu ⊢
      exact_mod_cast hu
    · rw [if_neg he] at hu ⊢
      rw [zero_mul]
      exact_mod_cast hu
  rw [expect_mul,expect_mul] at hm
  exact nonneg_of_mul_nonneg_right ((mul_nonneg ha hn).trans hm) (by exact_mod_cast hk)

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.basic
#print axioms L128.Bound23.Price.Projection.column_paid
