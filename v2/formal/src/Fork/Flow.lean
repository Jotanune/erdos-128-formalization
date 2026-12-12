import Fork.Blend
import Fork.Alpha

namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal Universal.Fill Curve.Reserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

structure Scene {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (r : ℕ → V) (s : Stamp) (α : ℝ) : Prop where
  sc : Context G w α
  stamp : s.test=true
  root : s.field.matches G r

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {r : ℕ → V} {s : Stamp} {α : ℝ}

def load (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (u : Blend) :=
  fun i => w i*u.entry (mask G r i)
def tot (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (u : Blend) :=
  ∑ i,load G w r u i
def score (s : Stamp) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (u : Blend) :=
  Blend.value s.n (s.law G w r) u

omit [Fintype V] in
theorem load_add (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (u v : Blend) :
    load G w r (.add 16 u v)=fun i => load G w r u i+load G w r v i := by
  funext i
  simp only [load,Blend.at_add (mask_lt G r i),mul_add]
omit [Fintype V] in
theorem load_sub (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (u v : Blend) :
    load G w r (.sub 16 u v)=fun i => load G w r u i-load G w r v i := by
  funext i
  simp only [load,Blend.at_sub (mask_lt G r i),mul_sub]
omit [Fintype V] in
theorem load_mul (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V)
    (a : ℤ) {b : ℕ} (hb : 0<b) (u : Blend) :
    load G w r (.mul 16 a b u)=fun i => a/(b:ℝ)*load G w r u i := by
  funext i
  simp only [load,Blend.at_mul (mask_lt G r i) _ hb]
  ring

omit [Fintype V] in
theorem load_one (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) :
    load G w r (.fixed 1)=w := by
  funext i
  simp [load,Blend.at_fixed (mask_lt G r i)]

theorem tot_one (hw : Normalized w) (G : SimpleGraph V) (r : ℕ → V) :
    tot G w r (.fixed 1)=1 := by rw [tot,load_one,hw.2]

theorem tot_add (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (u v : Blend) :
    tot G w r (.add 16 u v)=tot G w r u+tot G w r v := by
  rw [tot,load_add,Finset.sum_add_distrib];rfl
theorem tot_sub (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (u v : Blend) :
    tot G w r (.sub 16 u v)=tot G w r u-tot G w r v := by
  rw [tot,load_sub,Finset.sum_sub_distrib];rfl
theorem tot_mul (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (a : ℤ)
    {b : ℕ} (hb : 0<b) (u : Blend) :
    tot G w r (.mul 16 a b u)=a/(b:ℝ)*tot G w r u := by
  rw [tot,load_mul G w r a hb,← Finset.mul_sum];rfl

omit [Fintype V] in
theorem raw_load (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (u : Blend) :
    localWeight G w r u.col=fun i => (u.den:ℝ)*load G w r u i := by
  funext i
  change w i*(atI u.col (mask G r i):ℝ)=(u.den:ℝ)*(w i*((atI u.col (mask G r i):ℝ)/u.den))
  rw [mul_left_comm _ (w i),mul_div_cancel₀ _ u.pos'.ne']

theorem raw_tot (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (u : Blend) :
    moment G w r u.col=(u.den:ℝ)*tot G w r u := by
  change (∑ i, localWeight G w r u.col i)=_
  rw [raw_load,← Finset.mul_sum];rfl

variable (h : Scene G w r s α)
include h

theorem Scene.product (u v : Blend) :
    score s G w r (.tens s u v false)=tot G w r u*tot G w r v := by
  simp only [score,Blend.value,Blend.tens,Blend.den_mk _ (Nat.mul_pos (Nat.mul_pos
    (by decide : 0<2) u.pos) v.pos),eval_mass h.stamp h.sc.tf h.root,raw_tot,
    Nat.cast_mul,Nat.cast_ofNat]
  have hu := u.pos'.ne'
  have hv := v.pos'.ne'
  field_simp <;> ring

theorem Scene.edge (u v : Blend) :
    score s G w r (.tens s u v true)=interaction G (load G w r u) (load G w r v) := by
  simp only [score,Blend.value,Blend.tens,Blend.den_mk _ (Nat.mul_pos (Nat.mul_pos
    (by decide : 0<2) u.pos) v.pos),eval_cross h.stamp h.sc.tf h.root,raw_load,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [interaction_scale,interaction_symm,interaction_scale,interaction_symm]
  have hu := u.pos'.ne'
  have hv := v.pos'.ne'
  field_simp <;> ring

theorem Scene.square (u : Blend) :
    score s G w r (.tens s u u true)=density G (load G w r u) := by
  rw [h.edge,interaction_self,density]

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Scene.product
#print axioms L128.Bound23.Price.Fork.Scene.edge
