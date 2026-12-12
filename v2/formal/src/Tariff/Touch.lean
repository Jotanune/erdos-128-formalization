import Tariff.Average

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
open Filter Topology
open Universal (Subweight)
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w Q P F : V → ℝ} {A : V → V → ℝ}

def cutoff : ℝ := 479/5000
def base : ℝ := 1/50-1/10^9
def line (b : ℝ) (A : V → V → ℝ) (P : V → ℝ) :=
  E A P * (1-mass P) - b*mass P

structure Touch (G : SimpleGraph V) (w : V → ℝ) (A : V → V → ℝ) (Q : V → ℝ)
    (b d k x : ℝ) : Prop where
  sc : Scene G w A
  half : High A w (1/50)
  sub : Subweight w Q
  b0 : base ≤ b
  b1 : b < 1/50
  k0 : 0 < k
  k1 : k ≤ cutoff
  mc : mass Q = 1/2+k
  xc : x = 1/2-k
  dc : d = 2*b/x
  hit : line b A Q = 0
  smaller : ∀ F, Subweight Q F → 1/2≤mass F → mass F < mass Q → 0 < line b A F

variable {b d k x : ℝ}
def delta (A : V → V → ℝ) (Q : V → ℝ) (d : ℝ) (i : V) := D A Q i-d
def gain (A : V → V → ℝ) (Q : V → ℝ) (d : ℝ) := N A Q (delta A Q d)
def Splus (A : V → V → ℝ) (Q : V → ℝ) (d : ℝ) (i : V) := max (delta A Q d i) 0
def lim (A : V → V → ℝ) (Q : V → ℝ) (k : ℝ) (i : V) : ℝ := if D A Q i < k then 1 else 0
def short (Q : V → ℝ) (A : V → V → ℝ) (k : ℝ) : V → ℝ := times Q (lim A Q k)
def variance (A : V → V → ℝ) (Q : V → ℝ) (d : ℝ) := lawMean Q (fun i=>delta A Q d i ^ 2)
variable {b d k x : ℝ}
namespace Touch
variable (h : Touch G w A Q b d k x)
include h

theorem qp : ∀ i, 0 ≤ Q i := fun i=>(h.sub i).1
theorem deg (i : V) : 0 ≤ D A Q i := D_nonneg h.sc h.qp i
theorem x0 : 0 < x := by linarith only [h.xc,show k≤479/5000 from h.k1]
theorem dx : d*x=2*b := (eq_div_iff h.x0.ne').mp h.dc
theorem gap : k<d := by
  have hk:=h.k1
  have hv : k*(1/2-k) ≤ cutoff*(1/2-cutoff) := by
    have hu : 0 ≤ 1/2-cutoff-k := by unfold cutoff at *;linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk) hu]
  have hb:=h.b0
  unfold base at hb
  unfold cutoff at hv
  exact lt_of_mul_lt_mul_right (show k*x<d*x by rw [h.dx,h.xc];linarith only [hb,hv]) h.x0.le

theorem dp : 0 < d := h.k0.trans h.gap
theorem eqE : 2*E A Q=d*mass Q := by
  have hh:=h.hit
  unfold line at hh
  have hm : 1-mass Q=x := by rw [h.mc,h.xc];ring
  rw [hm] at hh
  apply mul_right_cancel₀ h.x0.ne'
  linarith only [hh,congrArg (fun z=>z*mass Q) h.dx]

theorem eq_b : E A Q - b = k*d := by
  have hd:=h.dx
  have he:=h.eqE
  rw [h.xc] at hd
  rw [h.mc] at he
  linarith only [hd,he]

theorem mean_delta : lawMean Q (delta A Q d)=0 := by
  have he : lawMean Q (D A Q)=2*E A Q := by rw [E,J];ring
  unfold delta
  rw [lawMean_sub,mean_const,he,h.eqE,mul_comm,sub_self]

theorem mean_gain : lawMean Q (gain A Q d)=variance A Q d := by
  unfold gain variance
  rw [commute h.sc]
  have hpt : (fun i=>delta A Q d i*D A Q i)=
      (fun i=>(delta A Q d i)^2 + delta A Q d i*d) :=
    funext fun _=>by unfold delta;ring
  rw [hpt,lawMean_add,mean_right,h.mean_delta,zero_mul,add_zero]

theorem withdraw {i : V} (hs : Subweight (row A Q i) F) (hf : mass F=k) :
    lawMean F (delta A Q d)<0 := by
  have ht:=inside (row_sub h.sc h.qp i) hs
  have hl : PhysicalHalf w (fun j=>Q j-F j) :=
    ⟨inside h.sub (residual ht),by change mass (fun j=>Q j-F j)=1/2;rw [mass_sub,h.mc,hf];ring⟩
  have hu := h.half _ hl
  rw [law_loss h.sc hs] at hu
  unfold delta
  rw [lawMean_sub,mean_const,hf]
  linarith only [hu,h.b1,h.eq_b]

theorem cap (i : V) (hi : 0<Q i) :
    delta A Q d i ≤ d*k/x := by
  let t:=min (Q i) k
  let F:=fun j=>if i=j then t else (0:ℝ)
  have ht : 0<t := lt_min hi h.k0
  have hs : Subweight Q F := by
    intro j
    by_cases hj : i=j
    · subst j; exact ⟨by simpa [F] using ht.le, by simpa [F] using (show t≤Q i from min_le_left _ _)⟩
    simp [F,hj,h.qp]
  have hm : mass F=t := by simp [mass,F]
  have hn : E A F=0 := by
    apply E_zero h.sc
    intro u v h₁ h₂
    have hu : i=u := by_contra fun hh=>h₁ (by simp [F,hh])
    have hv : i=v := by_contra fun hh=>h₂ (by simp [F,hh])
    subst u;subst v
    exact G.loopless i
  have hp : J A F Q=t*D A Q i := by simp [J,lawMean,F]
  have hu := h.smaller _ (residual hs)
    (by rw [mass_sub,h.mc,hm];linarith only [show t≤k from min_le_right _ _])
    (by rw [mass_sub,hm]; linarith only [ht])
  have hx : 1-mass Q=x := by rw [h.xc,h.mc];ring
  have hq:=h.hit
  unfold line at hq hu
  rw [E_sub h.sc,J_sym h.sc,hp,hn,mass_sub,hm] at hu
  rw [hx] at hq
  rw [show 1-(mass Q-t)=x+t by linarith only [hx]] at hu
  have hh : D A Q i*x ≤ E A Q+b :=
    le_of_mul_le_mul_left (by linarith only [hu,hq,mul_nonneg (sq_nonneg t) (h.deg i)]) ht
  unfold delta
  rw [le_div_iff₀ h.x0]
  have hd:=h.dx
  have he:=h.eqE
  rw [h.mc] at he
  rw [h.xc] at hd ⊢ hh
  linarith only [he,hd,hh]
end Touch

end
end L128.Tariff
#check L128.Tariff.Touch.mean_gain
#print axioms L128.Tariff.Touch.mean_gain
#check L128.Tariff.Touch.withdraw
#print axioms L128.Tariff.Touch.withdraw
#check L128.Tariff.Touch.cap
#print axioms L128.Tariff.Touch.cap
