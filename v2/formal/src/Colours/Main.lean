import Colours.Graph
import Colours.Complete

/-! A strict density inequality for three-colourable supports, with arbitrary real vertex weights and edge intensities. No external graph theorem is assumed. -/
namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}


open L128.Colours.Data (witness admissible terminal)

theorem weighted (h : Scene G w A) (c : Proper G χ)
    {b : ℝ} (hb : 1/50≤b) (high : b≤beta A w) :
    50*b*(4859/20000) < rho A w :=
  scaled admissible terminal h c hb high

/-- Symmetric intensities on a proper three-coloured triangle-free support.
The mass and the entries are allowed to vanish. -/
theorem intensities (hw : Normalized w) (hs : ∀ i j,A i j=A j i)
    (lo : ∀ i j,0≤A i j) (hi : ∀ i j,A i j≤1)
    (tf : ∀ i j k,A i j ≠ 0 → A j k ≠ 0 → A k i=0)
    (c : ∀ i j,A i j ≠ 0 → χ i ≠ χ j)
    {b : ℝ} (hb : 1/50≤b) (high : b≤beta A w) :
    50*b*(4859/20000) < rho A w := by
  let G : SimpleGraph V := {
    Adj := fun i j=>A i j≠0
    symm := by intro i j e; exact (hs j i).trans_ne e
    loopless := by intro i e; exact c _ _ e rfl }
  have scene : Scene G w A := ⟨fun i j k p q t=>t (tf i j k p q),
    hw,hs,lo,hi,fun _ _ h=>not_ne_iff.mp h⟩
  exact weighted scene c hb high

theorem physical (h : Scene G w A) (c : Proper G χ)
    (hr : rho A w≤4859/20000) :
    ∃ f,PhysicalHalf w f ∧ E A f<1/50 :=
  support_case admissible terminal h c hr

theorem simple (tf : TriangleFree G) (hw : Normalized w) (c : Proper G χ)
    (hr : 2*energy G w≤4859/20000) :
    ∃ f,PhysicalHalf w f ∧ energy G f<1/50 :=
  graph_case admissible terminal tf hw c hr

theorem ordinary {W : Type} [Fintype W] {H : SimpleGraph W} {colour : W→Fin 3}
    (tf : TriangleFree H) (c : Proper H colour) (hn : 0<Fintype.card W)
    (he : 40000*H.edgeSet.ncard≤4859*Fintype.card W^2) :
    ∃ D : Finset W,D.card=Fintype.card W/2 ∧
      50*(H.induce (D:Set W)).edgeSet.ncard<Fintype.card W^2 :=
  discrete_case admissible terminal tf c hn he

end
end L128.Colours
#check L128.Colours.weighted
#check L128.Colours.intensities
#check L128.Colours.physical
#check L128.Colours.simple
#check L128.Colours.ordinary
#print axioms L128.Colours.weighted
#print axioms L128.Colours.intensities
#print axioms L128.Colours.physical
#print axioms L128.Colours.simple
#print axioms L128.Colours.ordinary
