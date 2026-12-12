import PetersenStability.Mean

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

def incline (x y T : ℝ) := 2*T*y/x^2
def bias (x ε : ℝ) := 5*ε/(1/2-x)

theorem loss_tangent {a s n J : ℝ} (hx : 0<x) (hy : y=1-x) (hh : h=1/2-x)
    (hp : 0<h) (ht : 0<T) (hs : s=1/2-a) (hu : 0<s) (hn : n=y-a)
    (hf : n^2*T ≤ s*n*j-h*s*J) (hc : j-fee x y T ≤5*ε) :
    J ≤ bias x ε*(y-a)-incline x y T*(a-y/2) := by
  have E :
      h*s*((j-fee x y T)/h*n-incline x y T*(a-y/2)) -
       (s*n*j-n^2*T) = 4*T*h^2/x^2*(a-y/2)^2 := by
    unfold incline fee
    field_simp
    rw [hn,hs,hh,hy]
    ring
  have nz : 0<n := by linarith only [hn,hs,hu,hh,hp,hy]
  have low : 0≤4*T*h^2/x^2*(a-y/2)^2 := by positivity
  have pre : J ≤ (j-fee x y T)/h*n-incline x y T*(a-y/2) := by
    apply (mul_le_mul_left (mul_pos hp hu)).mp
    linarith only [E,low,hf]
  refine pre.trans (sub_le_sub ?_ le_rfl)
  rw [←hn,bias,←hh]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hp.le) nz.le

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem residual_offers (i : V) :
    let a := weightedDegree G Y i
    let n := y-a
    let s := 1/2-a
    let h := 1/2-x
    n^2*lowerT ε ≤ s*n*energy G Y-h*s*loss G Y i ∧
    n^2*lowerT ε ≤ n^2*energy G X+n*h*(interaction G X Y-interaction G X (side G Y i))+h^2*loss G Y i := by
  let a := weightedDegree G Y i
  let s := 1/2-a
  let n := y-a
  let h := 1/2-x
  let A := side G Y i
  let Z := outside G Y i
  have m := neigh_split p.tf p.d.right p.d.second i
  have hs : 0<s := sub_pos.mpr (trace_lt p.d p.H p.tp m)
  have hn : n=s+h := by unfold n s h;linarith only [p.xy]
  have hp := p.hp
  have hn' : 0<n := by unfold h at hn;linarith only [hn,hs,hp]
  have pay : interaction G A Z=energy G Y-energy G Z := by
    rw [m.total]
    unfold A Z
    ring
  have fee : interaction G X Z=interaction G X Y-interaction G X A := by
    have H := interaction_shift G X A Z 1
    simp only [one_mul,A,Z,m.join] at H
    unfold A Z
    linarith only [H]
  constructor
  · have H := fill p.H m.left m.right (fun v=>(m.join v).le.trans (p.d.upper v))
      m.massB hs.le (by change s≤n;rw [hn];exact le_add_of_nonneg_right hp.le)
      hn' (by rw [m.massA];unfold s a;ring)
    rw [pay,m.indep] at H
    change n^2*lowerT ε≤n^2*0+n*s*(energy G Y-energy G Z)+s^2*energy G Z at H
    change n^2*lowerT ε≤ s*n*energy G Y-h*s*energy G Z
    rw [hn] at H ⊢
    linarith only [H]
  · have H := fill p.H p.d.left m.right
      (fun v=>(add_le_add le_rfl ((le_add_of_nonneg_left (m.left v)).trans (m.join v).le)).trans
        (p.d.join v).le)
      m.massB hp.le (by change h≤n;rw [hn];exact le_add_of_nonneg_left hs.le)
      hn' (by rw [p.d.first];ring)
    rwa [fee] at H

theorem upper_loss (i : V) :
    loss G Y i ≤ bias x ε*(y-weightedDegree G Y i)-
      incline x y (lowerT ε)*(weightedDegree G Y i-y/2) := by
  exact loss_tangent p.xp p.xy rfl p.hp p.tp rfl
    (sub_pos.mpr (trace_lt p.d p.H p.tp (neigh_split p.tf p.d.right p.d.second i)))
    rfl (p.residual_offers i).1 (p.bounds.signed.1.trans p.bounds.e_small)

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.loss_tangent
#print axioms L128.PetersenStability.Near.residual_offers
#print axioms L128.PetersenStability.Near.upper_loss

