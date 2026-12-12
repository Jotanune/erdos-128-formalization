import Density.Conversion
import Density.Complete

/-! The strict low-density theorem and its ordinary graph corollary. No external graph inequality or certificate hypothesis remains. -/
namespace L128.Density
open Erdos128 Finset L128.Colours L128.Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g : V → ℝ}


open L128.Density.Data (checked all_negative)

theorem weighted (h : Scene G w A) {b : ℝ} (hb : 1/50≤b) (high : b≤beta A w) :
    (7751/800)*b < rho A w :=
  Kit.scaled checked all_negative h hb high

/-- All intensities and weights are real and may vanish. A strictly positive
entry can occur only on a triangle-free support. -/
theorem intensities (hw : Normalized w) (hs : ∀ i j,A i j=A j i)
    (lo : ∀ i j,0≤A i j) (hi : ∀ i j,A i j≤1)
    (tf : ∀ i j k,A i j ≠ 0 → A j k ≠ 0 → A k i=0)
    {b : ℝ} (hb : 1/50≤b) (high : b≤beta A w) :
    (7751/800)*b < rho A w := by
  let G : SimpleGraph V := {
    Adj := fun i j=>A i j≠0
    symm := by intro i j e; exact (hs j i).trans_ne e
    loopless := by intro i e; exact e (tf i i i e e) }
  have scene : Scene G w A := ⟨fun i j k l m n=>n (tf i j k l m),
    hw,hs,lo,hi,fun _ _ h=>not_ne_iff.mp h⟩
  exact weighted scene hb high

theorem physical (h : Scene G w A) (hr : rho A w≤7751/40000) :
    ∃ f,PhysicalHalf w f ∧ E A f<1/50 :=
  Kit.half checked all_negative h hr

theorem simple (tf : TriangleFree G) (hw : Normalized w) (hr : 2*energy G w≤7751/40000) :
    ∃ f,PhysicalHalf w f ∧ energy G f<1/50 :=
  Kit.graph_case checked all_negative tf hw hr

theorem original (tf : TriangleFree G) (hw : Normalized w)
    {b : ℝ} (hb : 1/50≤b) (high : b≤L128.Bound23.beta G w) :
    (7751/800)*b < 2*energy G w := by
  rw [←adjacency_rho]
  apply weighted (adjacency_scene tf hw) hb
  rw [beta,show E (adjacency G)=energy G from funext (adjacency_energy G)]
  exact high

theorem ordinary {W : Type} [Fintype W] {H : SimpleGraph W}
    (tf : TriangleFree H) (hn : 0<Fintype.card W)
    (he : 80000*H.edgeSet.ncard≤7751*Fintype.card W^2) :
    ∃ D : Finset W,D.card=Fintype.card W/2 ∧
      50*(H.induce (D:Set W)).edgeSet.ncard<Fintype.card W^2 :=
  Kit.discrete checked all_negative tf hn he

end
end L128.Density
#check L128.Density.weighted
#check L128.Density.intensities
#check L128.Density.physical
#check L128.Density.simple
#check L128.Density.original
#check L128.Density.ordinary
#print axioms L128.Density.weighted
#print axioms L128.Density.intensities
#print axioms L128.Density.physical
#print axioms L128.Density.simple
#print axioms L128.Density.original
#print axioms L128.Density.ordinary
