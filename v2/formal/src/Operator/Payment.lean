import Operator.Anchors

/- There are two legitimate uses. An affine average of two independent
   majorants pays for the same exposure at both anchors. A corrected
   payment uses the same matrix and the same mark throughout. -/
namespace L128.Bound23.Operator
open Universal Erdos128 Host Host.Plain Flags PSD Price
set_option maxHeartbeats 1300000

structure Pair where
  base : Base
  lo : ℚ
  hi : ℚ
  lower : Part
  other : Option Part

def Pair.upper (p : Pair) : Part := p.other.getD p.lower
def Pair.mid (p : Pair) := if p.base.n = 6 then (p.lo+p.hi)/2 else p.lo
def Pair.correction (p : Pair) (s : ℚ) : ℚ := if p.other.isSome then 0 else s-p.mid
def Pair.test (p : Pair) : Bool :=
  p.base.test && p.lower.test p.base && p.upper.test p.base && decide (p.lo < p.hi)
def Pair.Valid (p : Pair) : Prop :=
  p.test = true ∧ (p.base.form p.lower).pos ∧ (p.base.form p.upper).pos

noncomputable section
def Pair.lowerValue (p : Pair) := literal p.base p.lower p.lo (p.correction p.lo)
def Pair.upperValue (p : Pair) := literal p.base p.upper p.hi (p.correction p.hi)
def Pair.value (p : Pair) (t : ℝ) (s : Tile) :=
  linear t (p.lowerValue s) (p.upperValue s)

variable {V : Type*} [Fintype V] {w : V → ℝ} {G : SimpleGraph V} {f : Base} {p : Pair}
    {c : Part} {t : ℝ}

theorem paid (hf : f.test = true) (hc : c.test f = true) (hm : (f.form c).pos)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (r : ℕ → V) (s : ℝ) :
    (s-density G w)*(max (-imbalance (purchased w (unit f G r))) 0*multiplierAt f G w r) ≤
      anchor f c G w r s 0 := by
  have hh := (branch hf hc tf hw ce r).matrix (X:=(f.form c).mat c.X) (Z:=(f.form c).mat c.J)
      (V:=(f.form c).mat c.V) (q:=(f.form c).vector) hm (distribution f G w r) s
  simpa only [anchor,evaluation,zero_mul,zero_div,add_zero] using hh

theorem corrected_price (f : Base) (c : Part) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V)
    (l h ξ t : ℝ) (he : density G w = linear t l h) :
    linear t (anchor f c G w r l (l-ξ)) (anchor f c G w r h (h-ξ)) =
        anchor f c G w r (density G w) 0 := by
  have he' : density G w = l + t*(h-l) := by rw [he];unfold linear;ring
  simp only [anchor,evaluation,linear,zero_mul,zero_div,add_zero]
  exact Universal.Price.exact_corr he'

theorem averaged_price (hp : p.Valid) (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w (23/1000)) (r : ℕ → V) (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : density G w = linear t p.lo p.hi) :
    0 ≤ conditional p.base G w r (p.value t) := by
  obtain ⟨hl,hm,hn⟩ := hp
  simp only [Pair.test,Bool.and_eq_true] at hl
  obtain ⟨⟨⟨hf,ha⟩,hb⟩,_⟩ := hl
  unfold Pair.value Pair.lowerValue Pair.upperValue
  rw [interpolate,actual hf hw,actual hf hw]
  by_cases hs : p.other.isSome = true
  · simp only [Pair.correction,hs,if_true,Rat.cast_zero]
    exact sweep_line ht hu he (paid hf ha hm tf hw ce r _) (paid hf hb hn tf hw ce r _)
  · have hh : p.upper = p.lower := by
      unfold Pair.upper
      cases h : p.other <;> simp [h] at hs ⊢
    simp only [Pair.correction,hs,Bool.false_eq_true,if_false,Rat.cast_sub,hh]
    rw [corrected_price _ _ _ _ _ _ _ _ _ he]
    simpa only [sub_self,zero_mul] using paid hf ha hm tf hw ce r (density G w)

theorem physical (hp : p.Valid) (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w (23/1000)) (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : density G w = linear t p.lo p.hi) :
    0 ≤ ∑ j ∈ Finset.range book8.size, (Terminal.plain tf).P w j *
      ((contents p.base.field j).map (p.value t)).sum := by
  have hf := hp.1
  simp only [Pair.test,Bool.and_eq_true] at hf
  exact law_transport tf hw hf.1.1.1 _ (fun r _ => averaged_price hp tf hw ce r ht hu he)

end
end L128.Bound23.Operator
#print axioms L128.Bound23.Operator.paid
#print axioms L128.Bound23.Operator.averaged_price
#print axioms L128.Bound23.Operator.physical
