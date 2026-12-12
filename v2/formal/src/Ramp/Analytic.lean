import Ramp.Curve
import Operator.Payment

namespace L128.Bound23.Ramp
open Universal Erdos128 Host Flags PSD Price Operator
set_option maxHeartbeats 1500000
abbrev light : ℚ := 37/500
abbrev heavy : ℚ := 2/25

def tariff (f : Base) (c : Part) (x : ℕ) : ℚ :=
  if c.root = 0 then 4*target + heavy*f.dev x else c.fee f x

noncomputable section
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {w : V → ℝ} {G : SimpleGraph V} {f : Base} {p : Pair}
    {c : Part} {t : ℝ}

def cost (f : Base) (c : Part) (G : SimpleGraph V) (r : ℕ → V) (v : V) :=
  (tariff f c (rootWord f G r v):ℝ)

theorem branches (bcl : Selection.Partitions.{u})
    (hf : f.test = true) (hc : c.test f = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : 59/200 ≤ density G w) (r : ℕ → V) :
    let P := purchased w (Operator.unit f G r)
    Universal.Price.Branches (23/1000) (density G w) (lawMean w (cost f c G r)) light
      (imbalance P) (2*energy G P) := by
  let P := purchased w (Operator.unit f G r)
  have hp := bought (G:=G) hf hw r
  constructor
  · intro hd
    by_cases h : c.root = 0
    · have H : lawMean w (cost f c G r) =
          4*(23/1000)+(heavy:ℝ)*imbalance P := by
        unfold cost
        simp only [tariff,h,if_true,Rat.cast_add,Rat.cast_mul,
          lawMean_add,lawMean_smul,mean_dev hw,lawMean_const hw]
        norm_num [P,target]
      rw [H]
      exact broad tf hw ce hp (balance_mass P) (by norm_num [heavy]) hd
    · have H : cost f c G r = ell f c G r := by
        ext v; simp [cost,tariff,h,ell]
      rw [H]
      exact (branch hf hc tf hw ce r).heavy hd
  · exact narrow bcl tf hw ce hr hp (balance_mass P) (by norm_num [light])

def literal' (f : Base) (c : Part) (s h : ℝ) (v : Tile) : ℝ :=
  let u := f.form c
  let i := f.which v.z
  let j := f.which v.w
  core s light h (if v.xy then (f.amount v.x:ℝ)*f.amount v.y else 0)
    (if v.xy then 1 else 0)
    (f.dev v.x) (f.dev v.y) (tariff f c v.x) (tariff f c v.y)
    ((f.q.signed i:ℝ)*f.q.signed j) (u.get u.X i j) (u.get u.V i j)

omit [Fintype V] in
theorem readAt' (G : SimpleGraph V) (f : Base) (c : Part) (s h : ℝ) (r : ℕ → V) (e z : V × V) :
    let i := Operator.index f G r
    let u := f.form c
    literal' f c s h (useAt f G r e z) =
       pairPrice G s light h (Operator.unit f G r) (dev f G r) (cost f c G r) e
        ((u.q.signed (i z.1):ℝ)*u.q.signed (i z.2))
        (u.get u.X (i z.1) (i z.2)) (u.get u.V (i z.1) (i z.2)) := by
  rcases shape f with hn|hn
  · have hh : (4:ℕ) ≠ 6 := by decide
    simp only [useAt,hh,if_false,literal',samplePairs,decide_eq_true_iff,pairPrice,edgeMoment,
      edgeBit,dev,cost,Operator.unit,Operator.index,rootWord,hn,Base.form]
  · simp only [useAt,hn,if_true,literal',samplePair,decide_eq_true_iff,pairPrice,edgeMoment,
      edgeBit,dev,cost,Operator.unit,Operator.index,rootWord,Base.which,Base.form]

def anchor' (f : Base) (c : Part) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (s h : ℝ) :=
  let u := f.form c
  let P := purchased w (Operator.unit f G r)
  let a := distribution f G w r
  Operator.evaluation s light h (2*energy G P) (density G w) (imbalance P) (lawMean w (cost f c G r))
      (multiplierAt f G w r) (quad (u.mat u.X) a) (quad (u.mat u.V) a)

theorem actual' (hf : f.test = true) (hw : Normalized w) (c : Part)
    (G : SimpleGraph V) (r : ℕ → V) (s h : ℝ) :
    conditional f G w r (literal' f c s h) = anchor' f c G w r s h := by
  have hi : ∀ i, Operator.index f G r i < (f.form c).dim := fun i =>
    (mask_bounds hf (mask_lt f G r i)).1
  simp only [conditional,readAt']
  rw [with_matrix G hw _ _ _ _ _ _ _ _ hi]
  have he : lawMean w (dev f G r) = imbalance (purchased w (Operator.unit f G r)) := mean_dev hw _ _ _
  rw [he];rfl

theorem paid' (bcl : Selection.Partitions.{u})
    (hf : f.test = true) (hc : c.test f = true) (hm : (f.form c).pos)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : 59/200 ≤ density G w) (r : ℕ → V) (s : ℝ) :
    (s-density G w)*(max (-imbalance (purchased w (Operator.unit f G r))) 0*multiplierAt f G w r) ≤
      anchor' f c G w r s 0 := by
  have hh := (branches bcl hf hc tf hw ce hr r).matrix (X:=(f.form c).mat c.X) (Z:=(f.form c).mat c.J)
      (V:=(f.form c).mat c.V) (q:=(f.form c).vector) hm (distribution f G w r) s
  simpa only [anchor',Operator.evaluation,zero_mul,zero_div,add_zero] using hh

theorem corrected (f : Base) (c : Part) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V)
    (l h ξ t : ℝ) (he : density G w = linear t l h) :
    linear t (anchor' f c G w r l (l-ξ)) (anchor' f c G w r h (h-ξ)) =
        anchor' f c G w r (density G w) 0 := by
  have he' : density G w = l + t*(h-l) := by rw [he];unfold linear;ring
  simp only [anchor',Operator.evaluation,linear,zero_mul,zero_div,add_zero]
  exact Universal.Price.exact_corr he'

def lower (p : Pair) := literal' p.base p.lower p.lo (p.correction p.lo)
def upper (p : Pair) := literal' p.base p.upper p.hi (p.correction p.hi)
def quoteAt (p : Pair) (t : ℝ) (x : Tile) := linear t (lower p x) (upper p x)

theorem averaged' (bcl : Selection.Partitions.{u}) (hp : p.Valid)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : 59/200 ≤ density G w) (r : ℕ → V) (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : density G w = linear t p.lo p.hi) :
    0 ≤ conditional p.base G w r (quoteAt p t) := by
  obtain ⟨hl,hm,hn⟩ := hp
  simp only [Pair.test,Bool.and_eq_true] at hl
  obtain ⟨⟨⟨hf,ha⟩,hb⟩,_⟩ := hl
  unfold quoteAt lower upper
  rw [interpolate,actual' hf hw,actual' hf hw]
  by_cases hs : p.other.isSome = true
  · simp only [Pair.correction,hs,if_true,Rat.cast_zero]
    exact sweep_line ht hu he (paid' bcl hf ha hm tf hw ce hr r _) (paid' bcl hf hb hn tf hw ce hr r _)
  · have hh : p.upper = p.lower := by
      unfold Pair.upper
      cases h : p.other <;> simp [h] at hs ⊢
    simp only [Pair.correction,hs,Bool.false_eq_true,if_false,Rat.cast_sub,hh]
    rw [corrected _ _ _ _ _ _ _ _ _ he]
    simpa only [sub_self,zero_mul] using paid' bcl hf ha hm tf hw ce hr r (density G w)

theorem physical' (bcl : Selection.Partitions.{u}) (hp : p.Valid)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : 59/200 ≤ density G w) (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : density G w = linear t p.lo p.hi) :
    0 ≤ ∑ j ∈ Finset.range Plain.book8.size, (Terminal.plain tf).P w j *
      ((contents p.base.field j).map (quoteAt p t)).sum := by
  have hf := hp.1
  simp only [Pair.test,Bool.and_eq_true] at hf
  exact law_transport tf hw hf.1.1.1 _ (fun r _ => averaged' bcl hp tf hw ce hr r ht hu he)

end
end L128.Bound23.Ramp
#print axioms L128.Bound23.Ramp.branches
#print axioms L128.Bound23.Ramp.physical'
