import Main_ForestBernsteinPanels
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open ForestArithmetic
variable {n : ℕ}

inductive Choice where
  | one | capacity | lowerHalf | tail | flip | upperHalf
  deriving DecidableEq

def Choice.positive : Choice→Bool
  | .flip | .upperHalf=>false
  | _=>true

def Choice.guard (a : Choice) (high : Bool) (lo : ℚ): Bool:=
  match a with
  | .lowerHalf=> !high
  | .upperHalf=>high
  | .tail=>decide (0<lo)
  | _=>true

def Choice.endpoint (a : Choice) (x : Input n):Linear n:=
  match a with
  | .capacity=>⟨x.α/x.h,-1/x.h⟩
  | .flip=>⟨0,1/x.h⟩
  | .lowerHalf | .upperHalf=>⟨1/2,0⟩
  | _=>⟨1,0⟩

def choiceCheck (a : Choice) (m : Method (n:=n)) (w : Multipliers) (o : ForestObservable)
    (high : Bool) (x : Input n) (box : Fin n→QInterval) (lo hi : ℚ):Bool:=
  let f:=intercept w o high x
  let s:=slope w o high x
  (a.guard high lo && m.quad (signPolynomial s a.positive).coeffs box lo hi 0) &&
  match a with
  | .tail=>m.cube (higherProduct f (tail x) s x.h) box lo hi 0
  | _=>m.quad (affineProduct f s (a.endpoint x)).coeffs box lo hi 0

theorem choice_sound (a : Choice) (m : Method (n:=n)) (w : Multipliers) (o : ForestObservable)
    (high : Bool) (x : Input n) (box : Fin n→QInterval) (lo hi : ℚ) (v : Fin n→ℝ)
    (hv : BoxContains box v) (d : ℝ) (hd : (lo:ℝ)≤d ∧ d≤(hi:ℝ))
    (ok : choiceCheck a m w o high x box lo hi=true) :
    DegreeTests ((intercept w o high x).eval v) ((tail x).eval v) ((slope w o high x).eval v)
      high d (x.h.eval v) (x.α.eval v):=by
  let f:=intercept w o high x
  let s:=slope w o high x
  simp only [choiceCheck,Bool.and_eq_true] at ok
  have signed:=quad_sound m (signPolynomial s a.positive) box lo hi 0 v hv d hd ok.1.2
  rw [Rat.cast_zero] at signed
  have gain (e : Linear n) (q : m.quad (affineProduct f s e).coeffs box lo hi 0=true) :
      (endpointPolynomial (f.eval v) (s.eval v) (e.eval v)).atDegree d≤0:=by
    simpa only [Rat.cast_zero,affine_eval] using quad_sound m (affineProduct f s e) box lo hi 0 v hv d hd q
  cases a with
  | one =>
    refine Or.inl ⟨positive_sign s v d signed,Or.inl ?_⟩
    simpa only [Choice.endpoint,Linear.eval,eval_one,eval_zero] using gain _ ok.2
  | capacity =>
    refine Or.inl ⟨positive_sign s v d signed,Or.inr (Or.inl ?_)⟩
    simpa only [Choice.endpoint,Linear.eval,eval_div,eval_neg,eval_one] using gain _ ok.2
  | lowerHalf =>
    have h : high=false:=by simpa [Choice.guard] using ok.1.1
    refine Or.inl ⟨positive_sign s v d signed,Or.inr (Or.inr (Or.inl ⟨h,?_⟩))⟩
    simpa only [Choice.endpoint,Linear.eval,eval_div,eval_one,eval_two,eval_zero] using gain _ ok.2
  | tail =>
    have p : 0<lo:=of_decide_eq_true ok.1.1
    have pr : (0:ℝ)<lo:=by exact_mod_cast p
    refine Or.inl ⟨positive_sign s v d signed,Or.inr (Or.inr (Or.inr ⟨pr.trans_le hd.1,?_⟩))⟩
    simpa only [Rat.cast_zero] using higher_sound m f (tail x) s x.h box lo hi 0 v hv d hd ok.2
  | flip =>
    refine Or.inr (Or.inl ⟨negative_sign s v d signed,Or.inl ?_⟩)
    simpa only [Choice.endpoint,Linear.eval,eval_div,eval_one,eval_zero] using gain _ ok.2
  | upperHalf =>
    refine Or.inr (Or.inl ⟨negative_sign s v d signed,Or.inr ⟨ok.1.1,?_⟩⟩)
    simpa only [Choice.endpoint,Linear.eval,eval_div,eval_one,eval_two,eval_zero] using gain _ ok.2

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.choice_sound
