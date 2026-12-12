import Curve.Maximise
import OMA.Peel

/- Scalar parameters of a neighbourhood and its complement. The two
cases of the reserve argument use exactly this common parameter set. -/
namespace L128.Curve.Reserve
open Erdos128 Universal
noncomputable section
set_option maxHeartbeats 1500000

structure Frame where
  q : ℝ
  r : ℝ
  a : ℝ
  D : ℝ
  d : ℝ
  x : ℝ
  t : ℝ
  s : ℝ
  qpos : 0 < q
  qhalf : q ≤ 1/2
  rpos : 0 < r
  apos : 0 < a
  ahalf : a ≤ 1/2
  dpos : 0 < d
  xnonneg : 0 ≤ x
  xle : x ≤ 1
  tlo : x*r ≤ t
  thi : t ≤ r
  snonneg : 0 ≤ s
  sum : a+d=1
  scale : x*d=a
  edge : t=2*D*(1+x)-x*r
  residue : d*s=r-t
  outside : d^2*s=r-2*D
  floor : 2*variance q*r ≤ x*(4*variance q+r)

variable {q a D r : ℝ}

def Frame.fromRoot (hq : 0 < q) (hq' : q ≤ 1/2) (hr : 0 < r)
    (hk : 4*variance q*r ≤ (8*variance q+r)*a)
    (hD : r*a ≤ D) (hD' : 2*D ≤ r) : Frame := by
  let d := 1-a
  let x := a/d
  let t := (2*D-a*r)/d
  let s := (r-2*D)/d^2
  have hv : 0 < variance q := mul_pos hq (by linarith)
  have ha : 0 < a := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) hk) (by positivity)
  have hh : a ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hD,hD']
  have hd : 0 < d := by unfold d;linarith
  have hx : 0 ≤ x := div_nonneg ha.le hd.le
  have hx' : x ≤ 1 := (div_le_one hd).mpr (by unfold d;linarith)
  have hxD : x*d = a := div_mul_cancel₀ _ hd.ne'
  have htD : t*d = 2*D-a*r := div_mul_cancel₀ _ hd.ne'
  have hsD : d^2*s = r-2*D := mul_div_cancel₀ _ (sq_pos_of_pos hd).ne'
  have hsum : a+d = 1 := by unfold d;ring
  have hor : 1+x=1/d := by unfold x d;field_simp
  have ht : t = 2*D*(1+x)-x*r := by
    rw [hor]
    unfold t x
    ring
  have has : a ≤ x := by
    calc
      _ = x*d := hxD.symm
      _ ≤ _ := mul_le_of_le_one_right hx (by linarith)
  refine ⟨q,r,a,D,d,x,t,s,hq,hq',hr,ha,hh,hd,hx,hx',?_,?_,?_,hsum,hxD,ht,?_,hsD,?_⟩
  · apply le_of_mul_le_mul_right _ hd
    linarith only [htD,hD,congrArg (fun z => z*r) hxD]
  · apply le_of_mul_le_mul_right _ hd
    linarith only [htD,hD',congrArg (fun z => z*r) hsum]
  · exact div_nonneg (sub_nonneg.mpr hD') (sq_nonneg _)
  · apply mul_left_cancel₀ hd.ne'
    linarith only [htD,hsD,congrArg (fun z => z*r) hsum]
  · linarith only [hk,mul_le_mul_of_nonneg_right has
      (show 0 ≤ 4*variance q+r by positivity),mul_nonneg ha.le hr.le]

theorem Frame.qle (p : Frame) : p.q ≤ 1 := by linarith only [p.qhalf]
theorem Frame.trunc (p : Frame) : 0 ≤ p.t :=
  (mul_nonneg p.xnonneg p.rpos.le).trans p.tlo
theorem Frame.inv (p : Frame) : (1+p.x)*p.d = 1 := by linarith only [p.scale,p.sum]
theorem Frame.bound (p : Frame) : p.s ≤ (1-p.x^2)*p.r := by
  apply le_of_mul_le_mul_left _ p.dpos
  linarith only [p.residue,p.tlo,congrArg (fun z => z*((1-p.x)*p.r)) p.inv]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {U : V → ℝ}

theorem choose_site (G : SimpleGraph V) (hw : Normalized U) :
    ∃ i, 0 < U i ∧ density G U * weightedDegree G U i ≤ neighborSecondDegree G U i := by
  obtain ⟨j,hj⟩ : ∃ i,0 < U i := by
    by_contra! h
    linarith only [hw.2,Finset.sum_nonpos (s:=Finset.univ) fun i _ => h i]
  by_contra! h
  have he : lawMean U (neighborSecondDegree G U) <
      lawMean U (fun i => density G U * weightedDegree G U i) := by
    apply Finset.sum_lt_sum
    · intro i _
      rcases (hw.1 i).eq_or_lt with hz|hp
      · rw [← hz,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (h i hp).le hp.le
    · exact ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (h j hj) hj⟩
  rw [U_swap,lawMean_smul,Fill.avg_degree] at he
  have hn := Fill.variance_nonneg G hw
  unfold Fill.variance Fill.second at hn
  simp only [pow_two] at hn
  linarith only [he,hn]

end
end L128.Curve.Reserve
#print axioms L128.Curve.Reserve.Frame.fromRoot
#print axioms L128.Curve.Reserve.Frame.bound
#print axioms L128.Curve.Reserve.choose_site

