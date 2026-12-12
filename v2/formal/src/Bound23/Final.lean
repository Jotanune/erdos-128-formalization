import Bound23.Programs
import Bound23.Census
import Balance.Selection
import Projection.Main

/-! The six graph-to-certificate implications and their union.
No data, row validity, selection cost or published inequality is
an input to the theorems below. -/
namespace L128.Bound23
open Erdos128 Lanes Universal Cover Price
universe u
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

theorem paid {p : Program} (hp : p ∈ programs) :
    Paid.{u} p.slab (p.rows.filter (fun x=>decide (4≤x.group))) :=
  with_projection Balance.partitions hp (Projection.prices Balance.partitions hp)

theorem program_bound {p : Program} (hp : p ∈ programs)
    (tf : TriangleFree G) (hw : Normalized w)
    (hr : Holds p.slab.active (density G w)) :
    beta G w < 23/1000 :=
  one_program Balance.partitions hp (Projection.prices Balance.partitions hp) tf hw hr

theorem weighted (tf : TriangleFree G) (hw : Normalized w) :
    HasCheapHalf G w (23/1000) :=
  Lanes.complete tf hw fun _ hp=>paid hp

theorem beta_lt (tf : TriangleFree G) (hw : Normalized w) :
    beta G w < 23/1000 :=
  (strict_iff G hw _).mpr (weighted tf hw)

open scoped Classical in
theorem original (G : SimpleGraph V) (w : V → ℝ)
    (tf : ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a)
    (hn : ∀ v, 0 ≤ w v) (hm : ∑ v, w v = 1) :
    ∃ f : V → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ w v) ∧ (∑ v, f v) = 1/2 ∧
        (∑ i, ∑ j, if G.Adj i j then f i * f j else 0) / 2 < 23/1000 := by
  obtain ⟨f,⟨hf,hs⟩,he⟩ := weighted (G:=G) tf (w:=w) ⟨hn,hm⟩
  exact ⟨f,hf,hs,he⟩

theorem finite_strict {W : Type} [Fintype W] (H : SimpleGraph W)
    (tf : TriangleFree H) (hn : 0 < Fintype.card W) :
    ∃ S : Finset W, S.card = Fintype.card W / 2 ∧
      1000 * (H.induce (S:Set W)).edgeSet.ncard < 23 * (Fintype.card W)^2 :=
  integer_transfer hn (weighted tf (Round.normalized hn))

theorem finite_weak {W : Type} [Fintype W] (H : SimpleGraph W)
    (tf : TriangleFree H) :
    ∃ S : Finset W, S.card = Fintype.card W / 2 ∧
      1000 * (H.induce (S:Set W)).edgeSet.ncard ≤ 23 * (Fintype.card W)^2 := by
  obtain ⟨S,hs,he⟩ := Round.finite_weak (G:=H) (b:=23/1000)
    (fun hn=>hasCheapHalf_hasHalfAtMost _ _ _ (weighted tf (Round.normalized hn)))
  refine ⟨S,hs,?_⟩
  exact_mod_cast (show 1000*((H.induce (S:Set W)).edgeSet.ncard:ℝ) ≤
    23*(Fintype.card W:ℝ)^2 by linarith only [he])

end L128.Bound23

#check L128.Bound23.original
#check L128.Bound23.beta_lt
#check L128.Bound23.finite_strict
#check L128.Bound23.finite_weak
#print axioms L128.Bound23.paid
#print axioms L128.Bound23.program_bound
#print axioms L128.Bound23.weighted
#print axioms L128.Bound23.beta_lt
#print axioms L128.Bound23.original
#print axioms L128.Bound23.finite_strict
#print axioms L128.Bound23.finite_weak
