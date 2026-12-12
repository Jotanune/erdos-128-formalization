import Bound23.FourSlots

/- Convert an ordered rooted observation to an ordinary eight-sample
   observable. In the six-root case there is no square multiplier. -/
namespace L128.Bound23
open Erdos128 Host Universal Universal.Price Flags PSD Bank
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {w : V → ℝ} {G : SimpleGraph V}
variable {f : Field} {u : Point} {q : Rule}

def two (x : Fin 2 → V) : V × V := (x 0,x 1)

theorem sample_two (hw : Normalized w) (F : V × V → ℝ) :
    lawMean (iid w 2) (fun x => F (two x)) = lawMean (Flags.productLaw w w) F := by
  rw [peel (n:=1)]
  have he (v : V) :
      lawMean (iid w 1) (fun x => F (two (Fin.cons (α:=fun _ => V) v x))) =
        lawMean w (fun z => F (v,z)) := by
    rw [peel (n:=0)]
    change lawMean w (fun z => lawMean (iid w 0) (fun _ => F (v,z))) = _
    simp only [lawMean_const (normalized_iid hw _)]
  simp only [he]
  exact (Flags.fubini w w (fun x y => F (x,y))).symm

theorem sample_four (hw : Normalized w) (F : V × V → V × V → ℝ) :
    lawMean (iid w 4) (fun x => F (two (first 2 x)) (two (last 2 x))) =
    lawMean (Flags.productLaw w w) (fun x => lawMean (Flags.productLaw w w) (F x)) := by
  rw [Flags.split_mean (a:=2) (b:=2)]
  simp only [first_append,last_append,sample_two hw]
  exact sample_two hw (fun p => lawMean (Flags.productLaw w w) (F p))

theorem eval_mean {A : Type*} [Fintype A] (p : A → ℝ) (q : Rule) (f : Field)
    (F : A → Point → ℝ) (C : Point → ℝ) (t : ℝ)
    (h : ∀ a, compatible a f = true → lawMean p (fun x => F x a) = C a)
    (hl : compatible q.left f = true) (hr : compatible q.right f = true)
    (hm : ∀ a c m, q.inner = some (a,c,m) → compatible m f = true) :
    lawMean p (fun x => q.eval t (F x)) = q.eval t C := by
  unfold Rule.eval
  cases hx : q.inner with
  | none =>
    simp only [linear,lawMean_add,lawMean_smul,h _ hl,h _ hr]
  | some a =>
    obtain ⟨i,j,m⟩ := a
    simp only [polar,lawMean_add,lawMean_smul,h _ hl,h _ hr,h _ (hm i j m hx)]

def portionBase (f : Field) (G : SimpleGraph V) (r : ℕ → V) (v : V) :=
  f.frac (f.index G r v)

def entries6 (f : Field) (G : SimpleGraph V) (r : ℕ → V) (x : Fin 2 → V) (u : Point) :=
  u.observation G (portionBase f G r) r (two x)

def entries4 (f : Field) (G : SimpleGraph V) (r : ℕ → V) (x : Fin 4 → V) (u : Point) :=
  extendBits u G (portionBase f G r) r (f.index G r) f.weighting
    (two (first 2 x)) (two (last 2 x))

theorem six_entry (h : f.weighting = .one)
    (hw : Normalized w) (G : SimpleGraph V) (r : ℕ → V) (hc : compatible u f = true) :
    lawMean (iid w 2) (fun x => entries6 f G r x u) = f.cost G w r u := by
  simp only [compatible,h,decide_eq_true_eq] at hc
  unfold entries6
  rw [sample_two hw (u.observation G (portionBase f G r) r),Point.expectation u G hw]
  simp only [Field.cost,h,Weighting.buffer,Weighting.fee,quote,Point.cost,hc,
    Int.cast_zero,zero_div,zero_mul]
  rfl

theorem four_entry (h : f.test = true)
    (hw : Normalized w) (G : SimpleGraph V) (r : ℕ → V) (hc : compatible u f = true) :
    lawMean (iid w 4) (fun x => entries4 f G r x u) = f.cost G w r u := by
  unfold entries4
  rw [sample_four hw (extendBits u G (portionBase f G r) r (f.index G r) f.weighting)]
  exact extended_average h hc G hw (portionBase f G r) r (Field.index_lt h G r)

def Admissible (q : Rule) (f : Field) : Prop :=
  compatible q.left f = true ∧ compatible q.right f = true ∧
  ∀ a c m, q.inner = some (a,c,m) → compatible m f = true

theorem admissible {b : Library} (h : linked b q = true) : Admissible q (b q.f) := by
  simp only [linked,Bool.and_eq_true] at h
  refine ⟨h.1.1.2,h.1.2,?_⟩
  intro a c m he
  have H := h.2
  rw [he] at H
  exact H

theorem tail_six (h : f.weighting = .one) (hc : Admissible q f)
    (hw : Normalized w) (G : SimpleGraph V) (r : ℕ → V) (t : ℝ) :
    lawMean (iid w 2) (fun x => q.eval t (entries6 f G r x)) = q.eval t (f.cost G w r) :=
  eval_mean _ q f _ _ t (fun _ hx => six_entry h hw G r hx) hc.1 hc.2.1 hc.2.2

theorem tail_four (h : f.test = true) (hc : Admissible q f)
    (hw : Normalized w) (G : SimpleGraph V) (r : ℕ → V) (t : ℝ) :
    lawMean (iid w 4) (fun x => q.eval t (entries4 f G r x)) = q.eval t (f.cost G w r) :=
  eval_mean _ q f _ _ t (fun _ hx => four_entry h hw G r hx) hc.1 hc.2.1 hc.2.2

end
end L128.Bound23
#print axioms L128.Bound23.sample_four
#print axioms L128.Bound23.tail_six
#print axioms L128.Bound23.tail_four
