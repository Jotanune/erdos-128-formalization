import Operator.PairMean

namespace L128.Bound23.Operator
open Universal Erdos128 Host Flags PSD Price
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type*} {w : V → ℝ} {G : SimpleGraph V} {f : Base}

def literal (f : Base) (c : Part) (s h : ℝ) (v : Tile) : ℝ :=
  let u := f.form c
  let i := f.which v.z
  let j := f.which v.w
  core s f.light h (if v.xy then (f.amount v.x:ℝ)*f.amount v.y else 0)
    (if v.xy then 1 else 0)
    (f.dev v.x) (f.dev v.y) (c.fee f v.x) (c.fee f v.y)
    ((f.q.signed i:ℝ)*f.q.signed j) (u.get u.X i j) (u.get u.V i j)

def useAt (f : Base) (G : SimpleGraph V) (r : ℕ → V) (e z : V × V) : Tile :=
  if f.n = 6 then samplePair G r e else samplePairs G r e z

def dev (f : Base) (G : SimpleGraph V) (r : ℕ → V) (i : V) :=
  (f.dev (rootWord f G r i):ℝ)

theorem readAt (G : SimpleGraph V) (f : Base) (c : Part) (s h : ℝ) (r : ℕ → V) (e z : V × V) :
    let i := index f G r
    let u := f.form c
    literal f c s h (useAt f G r e z) =
       pairPrice G s f.light h (unit f G r) (dev f G r) (ell f c G r) e
        ((u.q.signed (i z.1):ℝ)*u.q.signed (i z.2))
        (u.get u.X (i z.1) (i z.2)) (u.get u.V (i z.1) (i z.2)) := by
  rcases shape f with hn|hn
  · have hh : (4:ℕ) ≠ 6 := by decide
    simp only [useAt,hh,if_false,literal,samplePairs,decide_eq_true_iff,pairPrice,edgeMoment,
      edgeBit,dev,ell,unit,index,rootWord,hn,Base.form]
  · simp only [useAt,hn,if_true,literal,samplePair,decide_eq_true_iff,pairPrice,edgeMoment,
      edgeBit,dev,ell,unit,index,rootWord,Base.which,Base.form]

variable [Fintype V]
def conditional (f : Base) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (F : Tile → ℝ) :=
  lawMean (Flags.productLaw w w) (fun e =>
    lawMean (Flags.productLaw w w) (fun z => F (useAt f G r e z)))

theorem law_transport (tf : TriangleFree G) (hw : Normalized w) (hf : f.test = true) (F : Tile → ℝ)
    (hu : ∀ r : ℕ → V, f.field.matches G r → 0 ≤ conditional f G w r F) :
    0 ≤ ∑ i ∈ Finset.range Plain.book8.size, (Terminal.plain tf).P w i *
      ((contents f.field i).map F).sum := by
  have hp : pass (edge f.field.edges) f.field.roots = true := by
    simp only [Base.test,Bool.and_eq_true] at hf
    exact hf.1.2
  rw [transport tf w hp (shape f)]
  apply mul_nonneg (by norm_num)
  rcases shape f with hn|hn
  · apply conditional_four hw hn
    intro r hr
    simpa only [conditional,useAt,hn,show (4:ℕ) ≠ 6 by decide,if_false,onPairs] using hu r hr
  · apply conditional_six hw hn
    intro r hr
    simpa only [conditional,useAt,hn,if_true,lawMean_const (product_normalized hw hw),onPair] using hu r hr

def distribution (f : Base) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) : Fin f.width → ℝ :=
  fun i => push w (index f G r) i
def multiplierAt (f : Base) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) :=
  mult (fun i : Fin f.width => (f.q.signed i:ℝ)) (distribution f G w r)

def anchor (f : Base) (c : Part) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (s h : ℝ) :=
  let u := f.form c
  let P := purchased w (unit f G r)
  let a := distribution f G w r
  evaluation s f.light h (2*energy G P) (density G w) (imbalance P) (lawMean w (ell f c G r))
      (multiplierAt f G w r) (quad (u.mat u.X) a) (quad (u.mat u.V) a)

theorem actual (hf : f.test = true) (hw : Normalized w) (c : Part)
    (G : SimpleGraph V) (r : ℕ → V) (s h : ℝ) :
    conditional f G w r (literal f c s h) = anchor f c G w r s h := by
  have hi : ∀ i, index f G r i < (f.form c).dim := fun i =>
    (mask_bounds hf (mask_lt f G r i)).1
  simp only [conditional,readAt]
  rw [with_matrix G hw _ _ _ _ _ _ _ _ hi]
  have he : lawMean w (dev f G r) = imbalance (purchased w (unit f G r)) := mean_dev hw _ _ _
  rw [he];rfl

theorem interpolate (w : V → ℝ) (f : Base) (G : SimpleGraph V) (r : ℕ → V)
    (F H : Tile → ℝ) (t : ℝ) :
    conditional f G w r (fun x => linear t (F x) (H x)) =
     linear t (conditional f G w r F) (conditional f G w r H) := by
  simp only [conditional,linear,lawMean_add,lawMean_smul]

end
end L128.Bound23.Operator
#print axioms L128.Bound23.Operator.actual
#print axioms L128.Bound23.Operator.law_transport
