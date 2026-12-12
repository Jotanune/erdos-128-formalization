import Bound23.Lower
import Bound23.West
import Bound23.Central
import Bound23.UpperA
import Bound23.UpperB
import Bound23.Tail
import Universal.Finite

/- All endpoints refer to the same fixed normalized weight. No maximizer
   reduction, no sign-changing division by a Bernstein weight. -/
namespace L128.Bound23
open Erdos128 Host Universal Cover
noncomputable section

def slabs : List Slab :=
  [Lower.slab, West.slab, Central.slab, UpperA.slab, UpperB.slab, Tail.slab]

theorem coverage : Cover.check (23/125) (1/2) (slabs.map Slab.active) = true := by
  decide +kernel

theorem dimension : (slabs.map fun s => s.panel.nodes * s.panel.hosts).sum = 5740 := by
  decide +kernel

theorem all_certified {s : Slab} (hs : s ∈ slabs) : s.test = true := by
  simp only [slabs,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Lower.certified
  · exact West.certified
  · exact Central.certified
  · exact UpperA.certified
  · exact UpperB.certified
  · exact Tail.certified

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

/-- The exact conclusion currently warranted by the signed terminal tables.
    In the counterexample range one of the six displayed physical averages
    is strictly smaller than its target. The lower inequalities require
    independent graph-to-row proofs, outside this theorem. -/
theorem six_separators (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w (23/1000)) :
    ∃ s ∈ slabs, Holds s.active (density G w) ∧ Holds s.support (density G w) ∧
      evaluation s tf w < (s.a:ℝ) * density G w * s.panel.scale := by
  obtain ⟨hl,hu⟩ := domain tf hw ce
  obtain ⟨_,hs,hr⟩ := Cover.sound coverage
    (x := density G w) (by push_cast; linarith only [hl]) (by push_cast; exact hu)
  obtain ⟨s,h,rfl⟩ := List.mem_map.mp hs
  have hc := all_certified h
  exact ⟨s,h,hr,(Slab.geometry hc hr).2.2.2.1,separate hc tf hw hr⟩

/-- Uniform consequence of the rounding lemma, including odd orders. -/
theorem integer_transfer {W : Type} [Fintype W] {H : SimpleGraph W}
    (hn : 0 < Fintype.card W) (hf : HasCheapHalf H (Round.uniform W) (23/1000)) :
    ∃ S : Finset W, S.card = Fintype.card W / 2 ∧
      1000 * (H.induce (S:Set W)).edgeSet.ncard < 23 * (Fintype.card W)^2 := by
  obtain ⟨S,hs,hh⟩ := Round.finite_strict hn hf
  refine ⟨S,hs,?_⟩
  exact_mod_cast (show 1000 * ((H.induce (S:Set W)).edgeSet.ncard:ℝ) <
    23 * (Fintype.card W:ℝ)^2 by linarith only [hh])

end
end L128.Bound23
#print axioms L128.Bound23.coverage
#print axioms L128.Bound23.dimension
#print axioms L128.Bound23.all_certified
#print axioms L128.Bound23.six_separators
#print axioms L128.Bound23.integer_transfer
