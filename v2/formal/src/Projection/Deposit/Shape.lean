import Projection.Deposit.Bill

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

open Universal Universal.Fill
def Chart.time (s : Chart) :=
  if s.sc then X 20 else scale (1/2) (X 20+1)
def Chart.raw (s : Chart) := C (s.lo/10000)+scale (s.Δ/10000) s.time
def channel (i : ℕ) := if i<20 then i else 31
def letter (i : ℕ) : Poly := if i<20 then X i else 1

/-- Pair observables. The index 447 is the unrestricted edge, whose
probability is the ambient density. Its presence is needed for the square
of the signed density coordinate. -/
def token (s : Chart) (i : ℕ) : Poly :=
  if i<441 then letter (i/21)*letter (i%21) else
  if i<447 then X (i-420) else s.raw
def profile (s : Chart) (i : ℕ) : Fork.Blend :=
  let f a b e := Fork.Blend.tens s.stamp (s.deposit a) (s.deposit b) e
  if i<441 then f (channel (i/21)) (channel (i%21)) false else
  if i<447 then f (slotPair (i-420)).1 (slotPair (i-420)).2 true
  else f 31 31 true

def Chart.cost (s : Chart) := 2*s.den*s.den

theorem Chart.cost_pos (s : Chart) : 0<s.cost :=
  Nat.mul_pos (Nat.mul_pos (by decide) s.den_pos) s.den_pos
theorem profile_cost (s : Chart) (i : ℕ) : (profile s i).den=s.cost := by
  have hw (a : ℕ) : (s.deposit a).den=s.den := Fork.Blend.den_mk _ s.den_pos
  unfold profile
  dsimp only
  split_ifs <;> simp only [Fork.Blend.tens,hw] <;> exact Fork.Blend.den_mk _ s.cost_pos

namespace Rooted
variable {s : Chart} [Fintype V] {r : ℕ→V} (h : Rooted s G w r)
omit [Fintype V] in
theorem unit (s : Chart) (G : SimpleGraph V) (w : V→ℝ) (r : ℕ→V) :
    load s G w r 31 = w := by
  have hd : (s.den:ℝ)≠0 := by exact_mod_cast s.den_pos.ne'
  funext v
  unfold load Fork.load
  rw [s.entry _ _ (Fork.mask_lt G r v)]
  simp [Chart.column,hd]

include h
theorem character (i : ℕ) : value (field s G w r) (letter i)=tot s G w r (channel i) := by
  by_cases hi:i<20
  · simp [letter,channel,hi,value_X,field]
  · simp only [letter,channel,hi,↓reduceIte,value_one]
    change 1 = ∑ v, load s G w r 31 v
    rw [unit,h.live.sc.hw.2]

omit h in
theorem clock_value :
    value (field s G w r) s.time=clock s (density G w) := by
  have he:field s G w r 20 = (if s.sc then clock s (density G w) else 2*clock s (density G w)-1) :=
    rfl
  cases hs:s.sc <;> simp only [Chart.time,hs,Bool.false_eq_true,↓reduceIte,
    value_scale,value_add,value_X,value_one,he]
  push_cast
  ring
omit h in
theorem unrestricted :
    value (field s G w r) s.raw=density G w := by
  have hd : (s.Δ:ℝ)≠0 := by exact_mod_cast s.delta.1.ne'
  rw [Chart.raw,value_add,value_C,value_scale,clock_value,clock]
  push_cast;field_simp;ring

theorem sense (i : ℕ) :
    Fork.score s.stamp G w r (profile s i)=value (field s G w r) (token s i) := by
  unfold profile token
  dsimp only
  split_ifs with ha hb
  · rw [h.live.product,value_mul,h.character,h.character]
  · rw [h.live.edge,value_X]
    have he:¬i-420<20 := by omega
    have hu:¬i-420=20 := by omega
    simp only [field,he,hu,↓reduceIte]
  · rw [h.live.edge,unrestricted]
    change interaction G (load s G w r 31) (load s G w r 31)=_
    rw [unit,interaction_self]
    rfl
theorem row (i : ℕ) :
    Fork.eval s.stamp.n (s.stamp.law G w r) (profile s i).col=
    s.cost*value (field s G w r) (token s i) := by
  have hx:=h.sense i
  rw [Fork.score,Fork.Blend.value,profile_cost] at hx
  rw [mul_comm]
  exact (div_eq_iff (by exact_mod_cast s.cost_pos.ne' : (s.cost:ℝ)≠0)).mp hx
end Rooted

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Chart.cost_pos
#print axioms L128.Bound23.Price.Projection.Deposit.profile_cost
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.unit
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.character
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.clock_value
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.unrestricted
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.sense
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.row
