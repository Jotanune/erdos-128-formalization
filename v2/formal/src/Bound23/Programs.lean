import Bound23.Link
import Bound23.Total
import Bound23.Minimum
import Projection.Fixed

/- Individual separation at the lettered intervals. The two outside
programs can already be run without any larger-host projection. -/
namespace L128.Bound23
open Erdos128 Lanes Universal Cover Price
universe u
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

theorem one_program (bcl : Selection.Partitions.{u})
    {p : Program} (hp : p ∈ programs)
    (tail : Paid.{u} p.slab (p.rows.filter (Projection.belongs p.slab)))
    (tf : TriangleFree G) (hw : Normalized w)
    (hr : Holds p.slab.active (density G w)) :
    beta G w < 23/1000 := by
  apply (strict_iff G hw _).mpr
  by_contra hn
  have ce := (noCheapHalf_iff_not_hasCheapHalf G w _).mpr hn
  have hh : p.slab ∈ slabs := by rw [← same_slabs]; exact List.mem_map_of_mem hp
  have hs := (Slab.geometry (all_certified hh) hr).2.2.2.1
  apply Lanes.contradiction hp tf hw hr
  intro x hx hg
  exact with_projection bcl hp tail tf hw ce hs x (List.mem_filter.mpr ⟨hx,decide_eq_true hg⟩)

theorem low_program (bcl : Selection.Partitions.{u})
    (tf : TriangleFree G) (hw : Normalized w)
    (hr : 2*energy G w ≤ 2617/10000) : beta G w < 23/1000 := by
  let p : Program := ⟨Lower.slab,LedgerA.entries⟩
  have hp : p ∈ programs := List.mem_cons_self
  by_cases cheap : HasCheapHalf G w (23/1000)
  · exact (strict_iff G hw _).mpr cheap
  have ce := (noCheapHalf_iff_not_hasCheapHalf G w _).mpr cheap
  have hl := (domain tf hw ce).1
  apply one_program bcl hp _ tf hw
  · change (↑((23:ℚ)/125) : ℝ) ≤ density G w ∧ density G w ≤ (↑((2617:ℚ)/10000) : ℝ)
    push_cast
    exact ⟨by linarith only [hl],hr⟩
  · have eq : p.rows.filter (Projection.belongs p.slab) =
        p.rows.filter (Projection.tagged .fixed p.slab) := by
      apply List.filter_congr
      intro x _
      simp only [p,Lower.slab,Projection.belongs,Projection.tagged,Projection.mechanism]
      split_ifs <;> decide
    intro W _ H z ht hz hc hb x hx
    rw [eq] at hx
    exact Projection.fixed hp ht hz hc hb x hx

theorem high_program (bcl : Selection.Partitions.{u})
    (tf : TriangleFree G) (hw : Normalized w)
    (hr : 3197/10000 ≤ 2*energy G w) : beta G w < 23/1000 := by
  let p : Program := ⟨Tail.slab,LedgerF.entries⟩
  have hp : p ∈ programs := by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  by_cases cheap : HasCheapHalf G w (23/1000)
  · exact (strict_iff G hw _).mpr cheap
  have ce := (noCheapHalf_iff_not_hasCheapHalf G w _).mpr cheap
  have hu := (domain tf hw ce).2
  apply one_program bcl hp _ tf hw
  · change (↑((3197:ℚ)/10000) : ℝ) ≤ density G w ∧ density G w ≤ (↑((1:ℚ)/2) : ℝ)
    push_cast
    exact ⟨hr,hu⟩
  · have eq : (p.rows.filter (Projection.belongs p.slab)).length = 0 := by decide +kernel
    rw [List.length_eq_zero_iff.mp eq]
    intro W _ H z _ _ _ _ x hx
    exact (List.not_mem_nil hx).elim
end L128.Bound23
#print axioms L128.Bound23.one_program
#print axioms L128.Bound23.low_program
#print axioms L128.Bound23.high_program
