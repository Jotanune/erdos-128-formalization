import Tariff.ShortRow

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

def response (A : V → V → ℝ) (Q : V → ℝ) (k a : ℝ) (i : V) :=
  (1/a)*N A Q (lim A Q k) i

theorem h_square {X n r v D : ℝ} (_hr : 0 ≤ r) (_hv : 0 ≤ v) (hn : 0 ≤ n) (hu : n ≤ 1) :
    2*r*X-r^2+2*v*(X*n)-(2*r*v+v^2)*n+
      0*((D+r)^2-2*(D+r)*(X+D)) ≤ X^2 := by
  linarith only [sq_nonneg (X-r-v*n),mul_nonneg (sq_nonneg v) (mul_nonneg hn (sub_nonneg.mpr hu))]
theorem l_square {X n r v D : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (hn : 0 ≤ n) (hu : X ≤ 0) :
    2*r*X-r^2+2*v*(X*n)-(2*r*v+v^2)*n+
      1*((D+r)^2-2*(D+r)*(X+D)) ≤ X^2 := by
  linarith only [sq_nonneg (X+D),mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv hn) hu,
    mul_nonneg (by positivity : 0 ≤ 2*r*v+v^2) hn]
variable {b d k x : ℝ}
namespace Touch
variable (h : Touch G w A Q b d k x)
include h
variable {a s p : ℝ} (t : Stats A Q d k a s p)
include t

theorem nbound (i : V) :
    0 ≤ response A Q k a i ∧ response A Q k a i ≤ 1 := by
  unfold response
  rw [N_def, one_div, inv_mul_eq_div]
  have hz:=h.low_nn
  have ha:=h.ap t
  exact ⟨div_nonneg (D_nonneg h.sc hz _) ha.le,
    (div_le_one ha).mpr ((D_mass h.sc hz _).trans t.ma.le)⟩

theorem nmean : lawMean Q (response A Q k a)=s := by
  unfold response
  rw [lawMean_smul,commute h.sc,shift]
  change 1/a*lawMean (short Q A k) (D A Q)=s
  rw [t.ms,one_div,inv_mul_cancel_left₀ (h.ap t).ne']

theorem nweight :
    lawMean Q (fun i=>delta A Q d i*response A Q k a i)=p := by
  unfold response
  simp only [mul_left_comm (delta A Q d _) (1/a) _]
  rw [lawMean_smul,swap h.sc,shift]
  change 1/a*lawMean (short Q A k) (gain A Q d)=p
  rw [t.mp,one_div,inv_mul_cancel_left₀ (h.ap t).ne']

/-- Use one nonnegative multiple of the normalized degree into the short rows.
The centring term on those rows has integral zero. -/
theorem square_bound {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) :
    a*((d-s)+r)^2 + 2*v*p -(2*r*v+v^2)*s - mass Q*r^2 ≤ variance A Q d := by
  let n:=response A Q k a
  let X:=delta A Q d
  let z:=d-s
  let ell:=lim A Q k
  have step (i : V) (_ : 0 < Q i) :
      2*r*X i-r^2+2*v*(X i*n i)-(2*r*v+v^2)*n i+
        ell i*((z+r)^2-2*(z+r)*(X i+z)) ≤ X i^2 := by
    unfold ell lim
    split
    · rename_i hlt
      exact l_square hr hv (h.nbound t i).1 (sub_nonpos.mpr (hlt.trans h.gap).le)
    exact h_square hr hv (h.nbound t i).1 (h.nbound t i).2
  have hl :
      lawMean Q (fun i=>ell i*((z+r)^2-2*(z+r)*(X i+z)))=a*(z+r)^2 := by
    rw [shift,lawMean_sub,mean_const,lawMean_smul,lawMean_add,mean_const]
    change mass (short Q A k)*(z+r)^2-2*(z+r)*(lawMean (short Q A k) (delta A Q d)+
      mass (short Q A k)*z)=_
    rw [L_mean t,t.ma]
    unfold z
    ring
  have hh:=mono h.qp step
  rw [lawMean_add,hl,lawMean_sub,lawMean_add,lawMean_sub,mean_const,lawMean_smul,
    lawMean_smul,lawMean_smul] at hh
  unfold n X at hh
  rw [h.nmean t,h.nweight t,h.mean_delta] at hh
  unfold variance z at *
  linarith only [hh]

theorem concentration {L m : ℝ} (hl : 0 < L) (hm : 0 ≤ m)
    (dom : mass Q+(2*m+m^2)*s ≤ 2*m*L) :
    a*(d-s+p/L)^2 ≤ variance A Q d := by
  let r:=p/L
  have hr:0≤r:=div_nonneg (h.budget t).1 hl.le
  have hh:=h.square_bound t hr (mul_nonneg hm hr)
  have he : p=r*L := (div_mul_cancel₀ _ hl.ne').symm
  change a*(d-s+r)^2 ≤ _
  change a*(d-s+r)^2+2*(m*r)*p - (2*r*(m*r)+(m*r)^2)*s-mass Q*r^2 ≤ _ at hh
  rw [he] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left dom (sq_nonneg r)]
end Touch

end
end L128.Tariff
#check L128.Tariff.Touch.square_bound
#print axioms L128.Tariff.Touch.square_bound
#check L128.Tariff.Touch.concentration
#print axioms L128.Tariff.Touch.concentration
