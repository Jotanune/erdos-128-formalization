import Chambers.Envelope
namespace L128.Bound23.Price.Chambers
set_option maxHeartbeats 1500000

variable {z : State} {s : Shape} {i : ℕ}

@[simp] theorem eval_o (z : State) : o.val z = 1 := by simp [Mon.val,o]
@[simp] theorem eval_h (z : State) : h.val z = z.h := by simp [Mon.val,h]
@[simp] theorem eval_m (z : State) : m.val z = z.m := by simp [Mon.val,m]
@[simp] theorem eval_a (z : State) : a.val z = z.a := by simp [Mon.val,a]
@[simp] theorem eval_q (z : State) : q.val z = z.q := by simp [Mon.val,q]
@[simp] theorem eval_t (z : State) : t.val z = z.t := by simp [Mon.val,t]
@[simp] theorem eval_p (z : State) : p.val z = z.p := by simp [Mon.val,p]
@[simp] theorem eval_j (z : State) : j.val z = z.j := by simp [Mon.val,j]
@[simp] theorem eval_k (z : State) : k.val z = z.k := by simp [Mon.val,k]
@[simp] theorem eval_x (z : State) : x.val z = z.x := by simp [Mon.val,x]

def guardMass : ℕ → Poly
  | 0 => [(2,o)]
  | 1 => [(2,m)]
  | 2 => [(2,a)]
  | 3 => [(2,o),(-4,a)]
  | 4 => [(1,o),(-2,h)]
  | _+5 => [(1,o),(2,h),(-2,m)]

def guardSign (i : ℕ) (b : Bool) : Poly :=
  if i = 0 then [(-1,h)] else if i = 1 then
    (if b then [(1,m),(-1,h)] else [(1,h)]) else [(1,h),(-1,m)]

def capacity : ℕ → Poly
  | 0 => [(1080000,p)]
  | 1 => [(1080000,j)]
  | 2 => [(1080000,k)]
  | 3 => [(135000,o),(-540000,h),(540000,h.times h),(-1080000,p)]
  | 4 => [(540000,m.times m),(-1080000,k)]
  | 5 => [(540000,m),(-1080000,h.times m),(-1080000,j)]
  | _+6 => [(1080000,t),(-1080000,t.times t)]

theorem mid_edges (b : Feasible s z i) (hi : i=1) :
    0 ≤ z.h ∧ z.h ≤ z.m := by
  rw [← b.match_quota hi]
  exact ⟨mul_nonneg b.m b.x,mul_le_of_le_one_right b.m b.xc⟩

theorem guardMass_ok (b : Bounds z) (n : ℕ) : 0 ≤ val z (guardMass n) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | _+5 =>
    norm_num [guardMass] <;> linarith only [b.m,b.a,b.ac,b.hu,b.cap]

theorem guardSign_ok (b : Feasible s z i) (c : Bool) : 0 ≤ val z (guardSign i c) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by have := b.zone;omega) with rfl|rfl|rfl
  · norm_num [guardSign];linarith only [b.above rfl]
  · have H := mid_edges b rfl
    cases c <;> norm_num [guardSign] <;> linarith only [H.1,H.2]
  · norm_num [guardSign];linarith only [b.below rfl]

theorem capacity_ok (b : Bounds z) (n : ℕ) : 0 ≤ val z (capacity n) := by
  have ht := mul_nonneg b.t (sub_nonneg.mpr b.tc)
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 =>
    norm_num [capacity] <;> linarith only [b.p,b.j,b.k,b.pc,b.kc,b.jc,ht]

def gap (e : Bool) : Poly :=
  if e then [(2,m),(-2,h)] else [(-2,h)]
def budget (e : Bool) : Poly :=
  if e then [(1080000,p),(2160000,j),(1080000,k),(-49680,o)]
  else [(1080000,p),(-49680,o)]
def isHeavy (i : ℕ) (e : Bool) : Bool := decide (i ≤ e.toNat)
def quoted (s : Shape) (i : ℕ) (e : Bool) : Poly :=
  let rate := if isHeavy i e then [(99360,o)] else
    [(108*(s.lo:ℤ)-99360,o),(108*(s.gap:ℤ),t)]
  budget e ++ scaled (-1) (mult (gap e) (rate ++ scaled 49680 (gap e)))

def mark (c : Bool) : Poly :=
  if c then [(2,h),(2,a)] else [(1,o),(-2,a)]
def bilinear (e : Bool) := scaled (-99360) (gap e)
def lower (e c : Bool) := scaled 49680 (mult (gap e) (mark c))

@[simp] theorem gap_val (z : State) (e : Bool) : val z (gap e)=z.delta e := by
  cases e <;> norm_num [gap,State.delta] <;> ring

@[simp] theorem budget_val (z : State) (e : Bool) :
    val z (budget e)=1080000*(z.cost e-2*target) := by
  cases e <;> norm_num [budget,State.cost,target] <;> ring

@[simp] theorem mark_val (z : State) (c : Bool) : val z (mark c)=1-2*z.mass c := by
  cases c <;> norm_num [mark,State.mass] <;> ring

theorem heavySign (b : Feasible s z i) (e : Bool) (hc : isHeavy i e = true) :
    0 ≤ z.delta e := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by have := b.zone;omega) with rfl|rfl|rfl
  · cases e <;> simp only [State.delta,Bool.false_eq_true,if_false,if_true] <;>
      linarith only [b.above rfl,b.m]
  · cases e
    · contradiction
    · change 0 ≤ 2*(z.m-z.h)
      linarith only [(mid_edges b rfl).2]
  · cases e <;> contradiction

theorem lightSign (b : Feasible s z i) (e : Bool) (hc : isHeavy i e = false) :
    z.delta e ≤ 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by have := b.zone;omega) with rfl|rfl|rfl
  · cases e <;> contradiction
  · cases e
    · change -2*z.h ≤ 0
      linarith only [(mid_edges b rfl).1]
    · contradiction
  · cases e <;> simp only [State.delta,Bool.false_eq_true,if_false,if_true] <;>
      linarith only [b.below rfl,b.m]

theorem quoted_ok (b : Feasible s z i) (e : Bool) : 0 ≤ val z (quoted s i e) := by
  cases hh : isHeavy i e
  · have hl := (b.gates e).light (lightSign b e hh)
    unfold State.rho target at hl
    norm_num [quoted,hh,target]
    linarith only [hl]
  · have hu := (b.gates e).heavy (heavySign b e hh)
    unfold target at hu
    norm_num [quoted,hh,target]
    linarith only [hu]

theorem lower_ok (b : Feasible s z i) (e c : Bool) (hh : isHeavy i e = true)
    (u v : ℝ) :
    0 ≤ val z (budget e)*u^2 + val z (bilinear e)*u*v + val z (lower e c)*v^2 := by
  have h := (b.gates e).keep (heavySign b e hh) c u v
  unfold target at h
  norm_num [bilinear,lower,target]
  linarith only [h]

end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.lower_ok
#print axioms L128.Bound23.Price.Chambers.quoted_ok
