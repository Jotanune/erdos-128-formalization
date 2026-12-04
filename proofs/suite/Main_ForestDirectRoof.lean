import Main_ForestDualGrid
namespace SparseHalfSuite.Cuts
noncomputable section

/-- A rational upper endpoint beyond the vertex excludes all larger
admissible moments, also when the value at the endpoint is exactly the cap. -/
theorem parabola_upper_cut {n k a b N : ℝ} (pos : 0<k) (pay : k*n^2+a*n≤b)
    (slope : 0≤2*k*N+a) (atN : b≤k*N^2+a*N) : n≤N := by
  by_contra! h
  have rise : 0<k*n+k*N+a := by linarith only [mul_pos pos (sub_pos.mpr h),slope]
  nlinarith only [mul_pos (sub_pos.mpr h) rise,pay,atN]

def tangentRoof (c k v lo hi : ℝ) :=
  k*v^2+max 0 (c-2*k*v)*hi+min 0 (c-2*k*v)*lo

theorem concave_tangent_roof {n c k v lo hi : ℝ} (nn : 0≤k) (low : lo≤n) (high : n≤hi) :
    c*n-k*n^2≤tangentRoof c k v lo hi := by
  have touch:=mul_nonneg nn (sq_nonneg (n-v))
  by_cases sg : 0≤c-2*k*v
  · have m:=mul_le_mul_of_nonneg_left high sg
    rw [tangentRoof,max_eq_right sg,min_eq_left sg];nlinarith only [m,touch]
  · have neg:=le_of_not_ge sg
    have m:=mul_le_mul_of_nonpos_left low neg
    rw [tangentRoof,max_eq_left neg,min_eq_right neg];nlinarith only [m,touch]

structure DirectEnvelope where
  qHi : ℝ
  nLo : ℝ
  quad : ℝ
  linear : ℝ
  rhs : ℝ
  N : ℝ
  k : ℝ
  C : ℝ
  tangent : ℝ
  intercept : ℝ
  positivePart : ℝ
  hLo : ℝ

def DirectEnvelope.small (b : DirectEnvelope) : Prop :=
  b.qHi≤b.N ∨ (0≤2*b.quad*b.N+b.linear ∧ b.rhs≤b.quad*b.N^2+b.linear*b.N)

structure DirectFit (b : DirectEnvelope) (z : CutAmounts) (cap : ℝ) : Prop where
  pos : 0<b.quad
  curvature : b.quad≤4+4*z.t
  price : b.linear≤4*(z.r-z.q)-(z.s-2*(4*z.t)*z.p)
  allowance : z.r*(z.s-z.r)≤b.rhs
  left : b.nLo≤max 0 (z.q-z.r)
  right : z.q≤b.qHi
  kPos : 0≤b.k
  kBound : b.k≤4*z.t
  coefficient : z.slope cap≤b.C
  mean : z.r*(z.h/2-z.price cap)≤b.intercept
  positive : z.r/2*max 0 (z.h/2-z.price cap)≤b.positivePart
  hPos : 0<b.hLo
  scale : b.hLo≤z.h

theorem direct_moment_enclosed (b : DirectEnvelope) (z : CutAmounts) (cap : ℝ) (fit : DirectFit b z cap)
    (cut : b.small) {n : ℝ} (ok : DirectRange z n) : b.nLo≤n ∧ n≤b.N := by
  obtain ⟨low,high,_,pay⟩:=ok
  have nn := (le_max_left 0 (z.q-z.r)).trans low
  refine ⟨fit.left.trans low,?_⟩
  rcases cut with noSplit|split
  · exact high.trans (fit.right.trans noSplit)
  · apply parabola_upper_cut fit.pos _ split.1 split.2
    exact (add_le_add (mul_le_mul_of_nonneg_right fit.curvature (sq_nonneg _))
      (mul_le_mul_of_nonneg_right fit.price nn)).trans (pay.trans fit.allowance)

theorem direct_envelope_sound (b : DirectEnvelope) (z : CutAmounts) (cap : ℝ) (fit : DirectFit b z cap)
    (cut : b.small) (jp : 0≤z.J)
    (jBill : b.intercept+tangentRoof b.C b.k b.tangent b.nLo b.N≤b.hLo*z.J)
    (bBill : 4*((b.positivePart+max 0 b.C*b.N)/b.hLo)+2*z.J≤z.r*z.H)
    (bPos : 0≤b.positivePart+max 0 b.C*b.N) : DirectBounds z cap := by
  intro n ok
  have ⟨lo,hi⟩:=direct_moment_enclosed b z cap fit cut ok
  have nn:=(le_max_left 0 (z.q-z.r)).trans ok.1
  have hs:=fit.hPos.trans_le fit.scale
  have cs:=mul_le_mul_of_nonneg_right fit.coefficient nn
  have ks:=mul_le_mul_of_nonneg_right fit.kBound (sq_nonneg n)
  have tangent:=concave_tangent_roof (c:=b.C) (v:=b.tangent) fit.kPos lo hi
  constructor
  · unfold CutAmounts.directJ
    apply (div_le_iff₀ hs).mpr
    have cj:=mul_le_mul_of_nonneg_right fit.scale jp
    linarith only [fit.mean,cs,ks,tangent,jBill,cj]
  · unfold CutAmounts.directB
    have cm:=mul_le_mul (max_le_max_left 0 fit.coefficient) hi nn (le_max_left _ _)
    have cap':=(div_le_div₀ bPos (add_le_add fit.positive cm) fit.hPos fit.scale)
    linarith only [bBill,cap']
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.parabola_upper_cut
#print axioms SparseHalfSuite.Cuts.concave_tangent_roof
#print axioms SparseHalfSuite.Cuts.direct_moment_enclosed
#print axioms SparseHalfSuite.Cuts.direct_envelope_sound
