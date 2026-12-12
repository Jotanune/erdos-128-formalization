import Chambers.Physical
import Universal.Branches

/-! A physical split from root masks. Both marked portions are proved
independent from the common-neighbour check, including repeated roots. -/
namespace L128.Bound23.Price.Chambers
open Erdos128 Host Flags Universal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
universe u

structure Stack (V : Type u) where
  P : V → ℝ
  U : V → ℝ
  A : V → ℝ
  Q : V → ℝ

variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ} {r : ℕ → V}
variable {s : Shape} {R : Stack V}

def Stack.part (R : Stack V) (b : Bool) (v : V) :=
  if b then R.P v-R.A v else R.A v

def Stack.portion (R : Stack V) (b : Bool) (v : V) :=
  if b then R.P v+R.U v else R.P v

structure Stack.Valid [Fintype V] (R : Stack V) (G : SimpleGraph V) (w : V → ℝ) : Prop where
  pn : ∀ i, 0 ≤ R.P i
  un : ∀ i, 0 ≤ R.U i
  capacity : ∀ i, R.P i + R.U i ≤ w i
  part : Subweight R.P R.A
  ql : ∀ i, -w i ≤ R.Q i
  qr : ∀ i, R.Q i ≤ w i
  zero : ∀ b, energy G (R.part b) = 0

def tag (s : Shape) (G : SimpleGraph V) (r : ℕ → V) (v : V) :=
  s.item (rootMask s.roots G r v)

def weight (s : Shape) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V)
    (X : Profile → ℤ) (v : V) : ℝ :=
  w v * (X (tag s G r v):ℝ) / s.d

def stack (s : Shape) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) : Stack V :=
  ⟨weight s G w r Profile.P,weight s G w r Profile.U,
    weight s G w r Profile.A,weight s G w r Profile.Q⟩

lemma tag_valid (h : s.Valid) (G : SimpleGraph V) (r : ℕ → V) (v : V) :
    (tag s G r v).valid s.d := h.compatible _ (mask_lt _ _ _ _)

lemma tile_zero (h : s.Valid) (tf : TriangleFree G) {u v : V} (adj : G.Adj u v)
    (w : V → ℝ) (r : ℕ → V) (b : Bool) :
    (stack s G w r).part b u * (stack s G w r).part b v = 0 := by
  let i := tag s G r u
  let j := tag s G r v
  obtain ⟨_,_,_,ha,hp,_⟩ := (show i.valid s.d from tag_valid h G r u)
  obtain ⟨_,_,_,hb,hq,_⟩ := (show j.valid s.d from tag_valid h G r v)
  have no : ¬ (0 < i.A ∧ 0 < j.A ∨ i.A < i.P ∧ j.A < j.P) :=
    fun m => no_edge h tf (h.common _ (mask_lt _ G r u) _ (mask_lt _ G r v) m) adj
  cases b
  · change (w u * (i.A:ℝ) / s.d)*(w v * (j.A:ℝ) / s.d) = 0
    rcases (show i.A = 0 ∨ j.A = 0 by omega) with hh|hh <;> simp [hh]
  · change (w u * (i.P:ℝ) / s.d - w u * (i.A:ℝ) / s.d)*
      (w v * (j.P:ℝ) / s.d - w v * (j.A:ℝ) / s.d) = 0
    rcases (show i.P = i.A ∨ j.P = j.A by omega) with hh|hh <;> simp [hh]

variable [Fintype V]

theorem stack_valid (h : s.Valid) (tf : TriangleFree G) (hw : Normalized w)
    (r : ℕ → V) : (stack s G w r).Valid G w := by
  let F := stack s G w r
  have limits (v : V) : 0 ≤ F.P v ∧ 0 ≤ F.U v ∧ F.P v+F.U v ≤ w v ∧
      0 ≤ F.A v ∧ F.A v ≤ F.P v ∧ -w v ≤ F.Q v ∧ F.Q v ≤ w v := by
    let x := tag s G r v
    obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := (show x.valid s.d from tag_valid h G r v)
    have hh : 0 < (s.d:ℝ) := by exact_mod_cast h.pos
    have H (a b : ℤ) (hab : a ≤ b) :
        w v * (a:ℝ) / s.d ≤ w v * (b:ℝ) / s.d :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (hw.1 v)) hh.le
    have E : w v * (s.d:ℝ) / s.d = w v := mul_div_cancel_right₀ _ hh.ne'
    unfold F stack weight
    dsimp only
    exact ⟨by simpa [x] using H _ _ ha,
      by simpa [x] using H _ _ hb,
      by simpa [x,Int.cast_add,mul_add,add_div,E] using H _ _ hc,
      by simpa [x] using H _ _ hd,H _ _ he,
      by simpa [x,E,neg_div] using H _ _ hf,
      by simpa [x,E] using H _ _ hg⟩
  refine ⟨fun i => (limits i).1,fun i => (limits i).2.1,fun i => (limits i).2.2.1,
     fun i => ⟨(limits i).2.2.2.1,(limits i).2.2.2.2.1⟩,fun i => (limits i).2.2.2.2.2.1,
     fun i => (limits i).2.2.2.2.2.2,?_⟩
  intro b
  unfold energy
  suffices hh : (∑ u, ∑ v, if G.Adj u v then F.part b u * F.part b v else (0:ℝ)) = 0 by
    exact (congrArg (· / 2) hh).trans (zero_div 2)
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  split
  · exact tile_zero h tf (by assumption) w r b
  · rfl

variable (R : Stack V)

def Stack.h := 1/2-∑ i, R.P i
def Stack.m := ∑ i, R.U i
def Stack.a := ∑ i, R.A i
def Stack.q := ∑ i, R.Q i
def Stack.p (G : SimpleGraph V) := 2*energy G R.P
def Stack.j (G : SimpleGraph V) := interaction G R.P R.U
def Stack.k (G : SimpleGraph V) := 2*energy G R.U

def Shape.time (s : Shape) (ρ : ℝ) := (10000*ρ-s.lo)/s.gap

structure State where
  h : ℝ
  m : ℝ
  a : ℝ
  q : ℝ
  t : ℝ
  p : ℝ
  j : ℝ
  k : ℝ
  x : ℝ

def Stack.state (G : SimpleGraph V) (t x : ℝ) : State :=
  ⟨R.h,R.m,R.a,R.q,t,R.p G,R.j G,R.k G,x⟩

end
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.stack_valid
