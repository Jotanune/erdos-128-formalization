import Cubic.Tests

namespace L128.Bound23.Cubic
open Erdos128 Host Host.Plain Flags Universal Price Operator
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
universe u

def Rule.paint (a : Rule) (z : Panel) (v : Tile) :=
  a.literal z (a.f.id v.x) (a.f.id v.y) (a.f.id v.z) (a.f.id v.w) v.xy

def Rule.pay (a : Rule) (t : ℝ) (v : Tile) :=
  linear t (a.paint a.lo v) (a.paint a.hi v)

variable {a : Rule} {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

omit [Fintype V] in
theorem pull_value (p : Data ℕ) (s : Side ℕ) (f : V → ℕ) (i j k l : V) (x y : ℝ) :
    (p.pull f).value (s.pull f) i j k l x y =
      p.value s (f i) (f j) (f k) (f l) x y := by rfl

theorem actual_value (h : Sound a) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V)
    (z : Panel) (C : V × V → ℝ)
    (hc : ∀ i j, (z.fixing (decide (G.Adj i j)):ℝ)/a.den=C (i,j)) :
    conditional a.f G w r (a.paint z) =
    observe (a.pts.pull (a.transfer G r)) ((a.side z).pull (a.transfer G r)) G w C := by
  simp only [conditional,product_law,Rule.paint,Rule.literal,useAt,h.four,
    show (4:ℕ) ≠ 6 by decide,if_false,samplePairs,hc,decide_eq_true_iff,observe,M4,
    edgeMoment,Rule.transfer,rootWord,pull_value,show (a.pts.pull (a.transfer G r)).p =
      a.pts.p ∘ a.transfer G r from rfl,Function.comp_apply]

theorem at_low (h : Sound a) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) :
    conditional a.f G w r (a.paint a.lo) =
    observe (a.pts.pull (a.transfer G r)) ((a.side a.lo).pull (a.transfer G r)) G w (fun _ => 0) :=
  actual_value h G w r a.lo _ (fun _ _ => h.low _)

theorem at_high (h : Sound a) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) :
    conditional a.f G w r (a.paint a.hi) =
    observe (a.pts.pull (a.transfer G r)) ((a.side a.hi).pull (a.transfer G r)) G w
      (Cubic.scaled ((a.side a.lo).pull (a.transfer G r)) ((a.side a.hi).pull (a.transfer G r)) G) := by
  apply actual_value h
  intro i j
  simp only [h.high,decide_eq_true_iff,Cubic.scaled,edgeBit,Side.pull]

theorem verified (ha : a.test = true) : Sound a := by
  simp only [Rule.test,Bool.and_eq_true] at ha
  exact sound ha.1.1

theorem success (bcl : Selection.Partitions.{u}) (ha : a.test = true) (tf : TriangleFree G)
    (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (he : density G w = linear t (a.side a.lo).s (a.side a.hi).s) :
    0 ≤ ∑ j ∈ Finset.range book8.size, (Terminal.plain tf).P w j *
      ((contents a.f.field j).map (a.pay t)).sum := by
  have hh : Sound a := verified ha
  apply law_transport tf hw hh.shape
  intro r _
  unfold Rule.pay
  rw [Operator.interpolate,at_low hh,at_high hh]
  exact (physical_data ha G r).pair bcl tf hw ce ht hu he

theorem previous (bcl : Selection.Partitions.{u}) (ha : a.test = true) (tf : TriangleFree G)
    (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hl : 59/200 ≤ density G w) (hu : density G w ≤ (a.side a.lo).s) :
    0 ≤ ∑ j ∈ Finset.range book8.size, (Terminal.plain tf).P w j *
      ((contents a.f.field j).map (a.paint a.lo)).sum := by
  have hh : Sound a := verified ha
  apply law_transport tf hw hh.shape
  intro r _
  rw [at_low hh]
  exact (physical_data ha G r).low bcl tf hw ce hl hu

end
end L128.Bound23.Cubic
#print axioms L128.Bound23.Cubic.success
#print axioms L128.Bound23.Cubic.previous
