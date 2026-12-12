import Bound23.Six
import Bound23.LedgerA
import Bound23.LedgerB
import Bound23.LedgerC
import Bound23.LedgerD
import Bound23.LedgerE
import Bound23.LedgerF

/- Statement about the actual sum, including all signed links, all
   objectives and all individually rounded coordinates. -/
namespace L128.Bound23.Lanes
open Erdos128 Host Universal Universal.Terminal Cover

structure Program where
  slab : Slab
  rows : List Term

def programs : List Program := [
  ⟨Lower.slab,LedgerA.entries⟩,
  ⟨West.slab,LedgerB.entries⟩,
  ⟨Central.slab,LedgerC.entries⟩,
  ⟨UpperA.slab,LedgerD.entries⟩,
  ⟨UpperB.slab,LedgerE.entries⟩,
  ⟨Tail.slab,LedgerF.entries⟩]

theorem same_slabs : programs.map Program.slab = slabs := rfl

theorem lengths : programs.map (fun p => p.rows.length) = [3689,3531,340,2069,1745,1634] := by
  simp only [programs,List.map_cons,List.map_nil,LedgerA.summed.size,LedgerB.summed.size,
    LedgerC.summed.size,LedgerD.summed.size,LedgerE.summed.size,LedgerF.summed.size]

theorem count_exact : (programs.map (fun p => p.rows.length)).sum = 13008 := by
  rw [lengths]
  decide

theorem reconciled {p : Program} (hp : p ∈ programs) : Tallied p.slab p.rows := by
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact LedgerA.exact
  · exact LedgerB.exact
  · exact LedgerC.exact
  · exact LedgerD.exact
  · exact LedgerE.exact
  · exact LedgerF.exact

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

theorem signed_sum {p : Program} (hp : p ∈ programs)
    (tf : TriangleFree G) (hw : Normalized w)
    (hr : Holds p.slab.active (density G w)) :
    (p.rows.map (valueAt p.slab tf w)).sum < (p.slab.a:ℝ) * density G w := by
  have hh : p.slab ∈ slabs := by rw [← same_slabs]; exact List.mem_map_of_mem hp
  exact numerical_separator (all_certified hh) (reconciled hp) tf hw hr

/-- This conclusion retains the actual violated inequality at the given
weight. It does not assert nonnegativity of the priced graph primitives. -/
theorem one_failed_sum (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w (23/1000)) :
    ∃ p ∈ programs, Holds p.slab.active (density G w) ∧ Holds p.slab.support (density G w) ∧
      (p.rows.map (valueAt p.slab tf w)).sum < (p.slab.a:ℝ) * density G w := by
  obtain ⟨s,h,ha,hs,_⟩ := six_separators tf hw ce
  rw [← same_slabs] at h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact ⟨p,hp,ha,hs,signed_sum hp tf hw ha⟩

end L128.Bound23.Lanes
#print axioms L128.Bound23.Lanes.count_exact
#print axioms L128.Bound23.Lanes.reconciled
#print axioms L128.Bound23.Lanes.signed_sum
#print axioms L128.Bound23.Lanes.one_failed_sum
