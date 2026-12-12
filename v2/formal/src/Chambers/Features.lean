import Chambers.Averages

namespace L128.Bound23.Price.Chambers
open Erdos128 Host Flags Universal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {s : Shape}

def reading (s : Shape) (G : SimpleGraph V) (r : ℕ → V) (a : Atom) (u : V × V) : ℝ :=
  feature s (observation s G r u) a

omit [Fintype V] in
lemma mass_reading (s : Shape) (G : SimpleGraph V) (r : ℕ → V) (i j : ℕ) :
    reading s G r (.mass i j) = fun u => (s.gap:ℝ) *
      (center s G r i u.1*center s G r j u.2 + center s G r j u.1*center s G r i u.2) := by
  funext u
  simp only [reading,feature,center,observation,Shape.pair,tag,
    Int.cast_mul,Int.cast_add,Int.cast_natCast]

omit [Fintype V] in
lemma contact_reading (s : Shape) (G : SimpleGraph V) (r : ℕ → V) :
    (reading s G r .internal = fun u => (s.gap:ℝ)*contact s G r Profile.P Profile.P u) ∧
    (reading s G r .between = fun u => (s.gap:ℝ)*contact s G r Profile.P Profile.U u) ∧
    (reading s G r .reserve = fun u => (s.gap:ℝ)*contact s G r Profile.U Profile.U u) := by
  refine ⟨?_,?_,?_⟩ <;> funext u <;>
    simp only [reading,feature,contact,wireEdge,observation,Shape.pair,tag,
      Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat] <;> ring

omit [Fintype V] in
lemma fresh_reading (s : Shape) (G : SimpleGraph V) (r : ℕ → V) :
    reading s G r .fresh = fun u => 2*(s.d:ℝ)^2*(10000*wireEdge G u-s.lo) := by
  funext u
  simp only [reading,feature,wireEdge,observation,Shape.pair,
    Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]

theorem feature_mean (hs : s.Valid) (hw : Normalized w) (G : SimpleGraph V)
    (r : ℕ → V) (x : ℝ) (a : Atom) :
    lawMean (Flags.productLaw w w) (reading s G r a) =
      toll s * a.word.val (estimate s G w r x) := by
  cases a with
  | mass i j =>
    rw [mass_reading,lawMean_smul,lawMean_add,Flags.independent w w (center s G r i) (center s G r j),
      Flags.independent w w (center s G r j) (center s G r i),center_sum hs hw G r x,
      center_sum hs hw G r x,Atom.word,Mon.times_val]
    unfold toll
    ring
  | internal =>
    rw [(contact_reading s G r).1,lawMean_smul,contact_sum hs,Fill.interaction_self,
      Atom.word,eval_p]
    simp only [toll,estimate,Stack.state,Stack.p,stack]
    ring
  | between =>
    rw [(contact_reading s G r).2.1,lawMean_smul,contact_sum hs,Atom.word,eval_j]
    simp only [toll,estimate,Stack.state,Stack.j,stack]
    ring
  | reserve =>
    rw [(contact_reading s G r).2.2,lawMean_smul,contact_sum hs,Fill.interaction_self,
      Atom.word,eval_k]
    simp only [toll,estimate,Stack.state,Stack.k,stack]
    ring
  | fresh =>
    rw [fresh_reading,lawMean_smul,lawMean_sub,lawMean_smul,lawMean_const (Flags.product_normalized hw hw),
      wireEdge_sum,Atom.word,eval_t]
    have hg : 0 < (s.gap:ℝ) := by unfold Shape.gap;split <;> norm_num
    simp only [toll,estimate,Stack.state,Shape.time]
    rw [mul_assoc _ (s.gap:ℝ),mul_div_cancel₀ _ hg.ne']

end
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.feature_mean
