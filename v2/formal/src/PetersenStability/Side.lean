import PetersenStability.Savings

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

/-- A cut satisfying the near-extremal assumptions. The two sides are
    disjoint and may contain vertices of weight zero. -/
structure Near (G : SimpleGraph V) (w X Y : V → ℝ) (ε x y : ℝ) : Prop where
  tf : TriangleFree G
  hw : Normalized w
  ep : 0≤ε
  eu : ε≤η
  d : Sides w X Y x y
  sep : ∀ i,X i=0 ∨ Y i=0
  order : x≤y
  cap : energy G X+energy G Y≤upperI ε
  H : NoCheapHalf G w (lowerT ε)

theorem near (tf : TriangleFree G) (hw : Normalized w) (ep : 0≤ε) (eu : ε≤η)
    (hc : cut G w≤upperI ε) (hb : lowerT ε≤beta G w) :
    ∃ X Y x y, Near G w X Y ε x y := by
  obtain ⟨S,hs,h⟩ := ordered G w
  refine ⟨_,_,_,_,tf,hw,ep,eu,sides hw S,?_,h,hs.le.trans hc,lower hw hb⟩
  intro i
  by_cases k : i ∈ S <;> simp [restricted,k]

def rate (x T : ℝ) := 8*T*(1/2-x)^2/x^2
def fee (x y T : ℝ) := T*y/x
def slack (x I T : ℝ) := (x*I+x^2*(1/2-x)/2-T)/x

theorem line_price (hx : 0<x) {a z : ℝ} (hc : line x y (1/2-x) a T ≤ x^2*z) :
    rate x T*(a-y/2) ≤ z-fee x y T := by
  have P : x^2*(rate x T*(a-y/2)+fee x y T)=line x y (1/2-x) a T := by
    unfold rate line fee
    field_simp
    ring
  linarith only [(mul_le_mul_left (pow_pos hx 2)).mp (P.le.trans hc)]

theorem line_link {C : ℝ} (hx : 0<x) (hy : 0<y) (hc : q+j≤I)
    (hl : line x y (1/2-x) (C/x) T ≤ x^2*(y*(q+j)+(1/2-x)*C)) :
    0 ≤ ((1/2-x)*x-rate x T)*(C/x-y/2)+y*slack x I T := by
  have E : y*I+(1/2-x)*C-fee x y T=(1/2-x)*x*(C/x-y/2)+y*slack x I T := by
    unfold fee slack
    field_simp
    ring
  linarith only [line_price hx hl,mul_le_mul_of_nonneg_left hc hy.le,E]

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem et : ε≤2/100000000000000 := p.eu
theorem xy : y=1-x := p.d.xy p.hw
theorem tp : 0<lowerT ε := by unfold lowerT;linarith only [p.et]

theorem domain : 3/8<x ∧ x<1/2 := by
  have hp := p.d.scaled p.H (by linarith only [p.xy,p.order])
  have hn := energy_nonneg G p.d.left
  have h := p.cap
  unfold upperI at h
  constructor
  · by_contra! hh
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/8)
      (show 5/8≤y by linarith only [p.xy,hh]) 2
    have le := mul_le_mul_of_nonneg_right hu p.tp.le
    unfold lowerT at le hp
    linarith only [le,h,hp,hn,p.et]
  · by_contra! hh
    have hl := scale p.H p.d.left (fun v =>
      (le_add_of_nonneg_right (p.d.right v)).trans (p.d.join v).le) p.d.first hh
    rw [show x=1/2 by linarith only [p.xy,p.order,hh]] at hl
    rw [show y=1/2 by linarith only [p.xy,p.order,hh]] at hp
    unfold lowerT at hl hp
    linarith only [hl,hp,h,p.et]

theorem xp : 0<x := by linarith only [p.domain.1]
theorem yp : 0<y := p.xp.trans_le p.order
theorem hp : 0<1/2-x := sub_pos.mpr p.domain.2

theorem floor : lowerT ε≤energy G X+x*(1/2-x)/2 := by
  let L : Set V := {i | 0<X i}
  have eq : restricted w L=X := by
    funext i
    by_cases h : 0<X i
    · have hY := (p.sep i).resolve_left h.ne'
      have e : w i=X i := by linarith only [p.d.join i,hY]
      simp [restricted,L,h,e]
    · have e := le_antisymm (not_lt.mp h) (p.d.left i)
      simp [restricted,L,e]
  have mass : setMass w L=x := by
    change (∑ i, restricted w L i) = x
    rw [eq,p.d.first]
  have H := obstruction_completion_bound G p.tf p.hw _ p.H L
    (by linarith only [mass,p.domain.1])
  rw [mass,eq,completion_cost p.domain.1 p.domain.2.le] at H
  exact H

theorem bounds :
    Bounds ε x y (1/2-x) (lowerT ε) (upperI ε) (rate x (lowerT ε))
      (fee x y (lowerT ε)) (slack x (upperI ε) (lowerT ε))
      (interaction G X Y/x-y/2) (energy G X) (energy G Y) := by
  obtain ⟨u,v⟩ := mean_tangent p.tf p.hw p.H p.tp p.d p.xp p.domain.2
  obtain ⟨a,b⟩ := p.domain
  refine ⟨p.ep,p.et,rfl,p.xy,rfl,rfl,a,b,mul_div_cancel₀ _ (pow_pos p.xp 2).ne',
    mul_div_cancel₀ _ p.xp.ne',mul_div_cancel₀ _ p.xp.ne',line_price p.xp u,p.cap,
    energy_nonneg G p.d.left,?_,line_link p.xp p.yp p.cap v⟩
  exact p.floor

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.near
#print axioms L128.PetersenStability.Near.domain
#print axioms L128.PetersenStability.Near.bounds

