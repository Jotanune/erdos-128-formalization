import Fork.Monomial
import Fork.Side

namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal Curve.Reserve
set_option maxHeartbeats 1500000

def massPair (s : Stamp) (x y : Blend) := Blend.tens s x y false
def edgePair (s : Stamp) (x y : Blend) := Blend.tens s x y true
def gap (s : Stamp) (p : Blend) :=
  Blend.sub s.n (edgePair s p p) (.mul s.n 46 1000 (massPair s (.fixed 1) (.fixed 1)))

inductive Boost where
  | nonneg (v : Blend)
  | slope
  | deficit (i : ℕ)

def Boost.valid (s : Stamp) : Boost → Bool
  | .nonneg v => below s (.fixed 0) v
  | .slope => true
  | .deficit i => decide (i < 4)

def Boost.factor (small up : Bool) (p : Blend) : Boost → Blend
  | .nonneg v => v
  | .slope => Blend.mul 16 (side up) 1 (shift p)
  | .deficit i => Blend.sub 16 (.mul 16 (capNum small) (capDen small) (.fixed 1)) (root i)

noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {r : ℕ → V} {s : Stamp} {small up : Bool} {p : Blend} {z : Boost}

def total (s : Stamp) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (xs : List Monomial) :=
  Monomial.amount s.n (s.law G w r) xs

theorem single (a : ℤ) (b : ℕ) (x y : Blend) (xs : List Monomial) :
    total s G w r (⟨a,b,x,y⟩::xs)= (a:ℝ)/(max b 1:ℕ)*score s G w r x*score s G w r y+
      total s G w r xs := by
  simp only [total,Monomial.amount,List.map_cons,List.sum_cons,Monomial.evalAt,score]

theorem last : total s G w r []=0 := by simp [total,Monomial.amount]

theorem score_add (x y : Blend) :
    score s G w r (.add s.n x y)=score s G w r x+score s G w r y :=
  Blend.val_add _ _ _ _
theorem score_sub (x y : Blend) :
    score s G w r (.sub s.n x y)=score s G w r x-score s G w r y :=
  Blend.val_sub _ _ _ _
theorem score_mul (a : ℤ) {b : ℕ} (hb : 0<b) (x : Blend) :
    score s G w r (.mul s.n a b x)=a/(b:ℝ)*score s G w r x :=
  Blend.val_mul _ _ _ hb _

variable (h : Directed G w r s small up p)
include h

theorem Directed.pair (x y : Blend) :
    score s G w r (massPair s x y)=tot G w r x*tot G w r y := h.on.product _ _
theorem Directed.edge (x y : Blend) :
    score s G w r (edgePair s x y)=interaction G (load G w r x) (load G w r y) := h.on.edge _ _
theorem Directed.square (x : Blend) :
    score s G w r (edgePair s x x)=density G (load G w r x) := h.on.square _

theorem Directed.gap :
    score s G w r (Fork.gap s p)=density G (load G w r p)-46/1000 := by
  rw [Fork.gap,score_sub,h.square,score_mul 46 (by decide : 0<1000),h.pair,tot_one h.on.sc.hw]
  norm_num

theorem Directed.factor (hz : z.valid s=true) :
    0 ≤ tot G w r (z.factor small up p) := by
  cases z with
  | nonneg x =>
    change below s (.fixed 0) x=true at hz
    have hh := h.on.order hz
    rw [load_zero] at hh
    exact Finset.sum_nonneg fun i _ => hh i
  | slope =>
    rw [Boost.factor,tot_mul _ _ _ _ (by decide : 0<1)]
    simpa using h.dir
  | deficit i =>
    have hi : i<4 := of_decide_eq_true hz
    have hp : 0 < capDen small := by cases small <;> decide
    rw [Boost.factor,tot_sub,tot_mul _ _ _ _ hp,tot_one h.on.sc.hw,tot_root _ _ _ hi,
      Int.cast_natCast,mul_one]
    exact sub_nonneg.mpr (h.on.sc.neighborhood _).le

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Directed.factor
