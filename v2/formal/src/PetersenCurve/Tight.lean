import PetersenCurve.Swap

/- Equality forces a regular cut, complementary independent traces and
constant internal degrees. All synchronizations are on positive masses. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

variable {i j : V}

structure Tight (G : SimpleGraph V) (w X Y : V → ℝ) (r : ℝ) : Prop where
  tf : TriangleFree G
  hw : Normalized w
  hr : start≤r
  hu : r<1/2
  d : Sides w X Y r (1-r)
  sep : ∀ i,X i=0 ∨ Y i=0
  H : NoCheapHalf G w (height r)
  fee : interaction G X Y=r*(1-r)/2
  small : energy G X=0
  large : energy G Y=budget r

theorem tight (tf : TriangleFree G) (hw : Normalized w) (hr : start≤r) (hu : r<1/2)
    (hc : cut G w≤budget r) (hb : height r≤beta G w) : ∃ X Y, Tight G w X Y r := by
  obtain ⟨S,hS,hs⟩ := ordered G w
  obtain ⟨hx,hC,hY,hX,-⟩ := rigidity tf hw hr hu (hS.le.trans hc) hs hb
  have d := sides hw S
  rw [d.xy hw,hx] at d
  refine ⟨_,_,tf,hw,hr,hu,d,?_,lower hw hb,hC,hX,hY⟩
  intro i
  by_cases h : i ∈ S <;> simp [restricted,h]

namespace Tight
theorem pos (p : Tight G w X Y r) : 0<r := by linarith only [start_data.1,p.hr]
theorem hpos (p : Tight G w X Y r) : 0<1/2-r := sub_pos.mpr p.hu

theorem upper_deg (p : Tight G w X Y r) (i : V) :
    weightedDegree G Y i ≤ (1-r)/2 := by
  have ht := height_pos p.hr p.hu
  have H := (tangent p.hw p.H ht p.d p.pos p.hu
      (neigh_split p.tf p.d.right p.d.second i)).1
  unfold line at H
  rw [p.large] at H
  have hp := p.hpos
  apply (mul_le_mul_left (show 0<8*height r*(1/2-r)^2 by positivity)).mp
  unfold budget at H
  unfold height at H ⊢
  linarith only [H]

theorem x_deg (p : Tight G w X Y r) (hi : 0<X i) :
    weightedDegree G Y i=(1-r)/2 := by
  have h : (1-r)/2-weightedDegree G Y i=0 := by
    refine zero_on_supp (f:=fun i => (1-r)/2-weightedDegree G Y i)
       p.d.left (fun j _=>sub_nonneg.mpr (p.upper_deg j)) ?_ hi
    simp only [mul_sub,sum_sub_distrib,←sum_mul,p.d.first,
      ←interaction_eq_degree_sum,interaction_symm G Y X,p.fee]
    linarith
  linarith only [h]

theorem split (p : Tight G w X Y r) (hi : 0<X i) :
    Split G Y (side G Y i) (outside G Y i) ((1-r)/2) ((1-r)/2) ∧
    energy G (outside G Y i)=0 := by
  have h := neigh_split p.tf p.d.right p.d.second i
  rw [p.x_deg hi,show 1-r-(1-r)/2=(1-r)/2 by ring] at h
  have u := p.pos
  have e := p.hpos
  have H := (offers p.d p.H h rfl e (s:=r/2)
    (by ring) (by linarith) (by ring) (by linarith)).takeZ
  rw [p.large] at H
  unfold height budget at H
  refine ⟨h,le_antisymm ?_ (energy_nonneg _ h.right)⟩
  apply (mul_le_mul_left (show 0<(1/2-r)*(r/2) by positivity)).mp
  linarith only [H]

theorem price (p : Tight G w X Y r) (a : Split G Y A Z ((1-r)/2) ((1-r)/2))
    (ez : energy G Z=0) :
    interaction G X A=(1-r)/2*(r/2) := by
  have u := p.pos
  have e := p.hpos
  have H := offers p.d p.H a rfl e (s:=r/2)
    (by ring) (by linarith) (by ring) (by linarith)
  have h := H.addA
  have t := H.addZ
  rw [p.small] at h
  rw [p.small,p.fee,ez] at t
  unfold height at h t
  refine le_antisymm ?_ ?_
  · apply (mul_le_mul_left (show 0<(1-r)/2*(1/2-r) from
        mul_pos (by linarith) e)).mp
    linarith only [t]
  · apply (mul_le_mul_left e).mp
    linarith only [h]

theorem marginal (p : Tight G w X Y r) (a : Split G Y A Z ((1-r)/2) ((1-r)/2))
    (ez : energy G Z=0) (hj : 0<A j) :
    weightedDegree G X j=r/2 ∧ weightedDegree G Y j=1/2-r := by
  have hA (v : V) : X v+A v ≤ w v :=
    (add_le_add le_rfl ((le_add_of_nonneg_right (a.right v)).trans
      (a.join v).le)).trans (p.d.join v).le
  have hZ (v : V) : Z v+A v ≤ w v :=
    (add_comm _ _).le.trans ((a.join v).le.trans (p.d.upper v))
  have u := p.pos
  have e := p.hpos
  have h : interaction G Z A=(1-r)/2*(1/2-r) := by
    rw [interaction_symm]
    have eq := a.total
    rw [ez,p.large] at eq
    unfold budget at eq
    linarith only [eq]
  have z : weightedDegree G Z j=1/2-r :=
    buy_constant p.H a.right a.left hZ a.massA (by linarith) (b:=r/2)
      (by linarith) (by linarith) (by rw [a.massB];ring)
      ez a.indep h (by unfold height;ring) hj
  refine ⟨buy_constant p.H p.d.left a.left hA a.massA (by linarith) e
      (by linarith) (by rw [p.d.first];ring) p.small a.indep (p.price a ez)
      (by unfold height;ring) hj,?_⟩
  have eq := deg_affine G A Z 1 j
  simp only [one_mul,a.join,deg_zero a.left a.indep hj,zero_add,z] at eq
  exact eq

theorem y_deg (p : Tight G w X Y r) (hj : 0<Y j) :
    weightedDegree G X j=r/2 ∧ weightedDegree G Y j=1/2-r := by
  obtain ⟨i,hi⟩ := mass_pos (U:=X) (by rw [p.d.first]; exact p.pos)
  obtain ⟨a,ez⟩ := p.split hi
  by_cases h : 0<side G Y i j
  · exact p.marginal a ez h
  have b : Split G Y (outside G Y i) (side G Y i) ((1-r)/2) ((1-r)/2) :=
    ⟨a.right,a.left,fun v => (add_comm _ _).trans (a.join v),a.massB,a.massA,ez⟩
  exact p.marginal b a.indep (by linarith only [a.join j,h,hj])

end Tight
end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.tight
#print axioms L128.PetersenCurve.Tight.split
#print axioms L128.PetersenCurve.Tight.y_deg

