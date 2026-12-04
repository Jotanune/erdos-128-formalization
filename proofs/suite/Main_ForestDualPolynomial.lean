import Main_ForestDualRead
namespace SparseHalfSuite.Cuts
noncomputable section

inductive ForestObservable where
  | residual
  | absolute
  deriving DecidableEq

def ForestObservable.value (o : ForestObservable) (r L d W : ℝ) :=
  match o with
  | .residual => -(d-r)*(W-L)
  | .absolute => d*|2*W-1|

def ForestObservable.constant (o : ForestObservable) (r L orientation d : ℝ) :=
  match o with
  | .residual => -r*L+L*d
  | .absolute => -orientation*d

def ForestObservable.coefficient (o : ForestObservable) (z : ForestRow) (h r orientation d : ℝ) :=
  match o with
  | .residual => z.e+r+(z.N*h-1)*d
  | .absolute => z.e+(z.N*h+2*orientation)*d

def ForestRow.fixedPart (z : ForestRow) (r L s q k p t C d : ℝ) :=
  let w := max 0 (q-d)
  (-(z.a*r))-z.B*r^2-z.e*L+(z.a+2*z.B*r-z.N*t)*d-z.B*d^2+
    z.B*((s-2*k*p)*w-k*w^2)+z.N*(C*w-k*w^2)

/-- The polynomial on a fixed price half is affine in the price. At
price exactly one half the indicator in the dual penalty is zero. -/
theorem affine_forest_row (z : ForestRow) (o : ForestObservable) (r L s q k p h t C d W : ℝ) :
    let high := 1/2<W
    let orientation : ℝ := if high then 1 else -1
    let w := max 0 (q-d)
    o.value r L d W+z.a*(d-r)+z.e*(W-L)+z.B*((s-2*k*p)*w-k*w^2-(d-r)^2)-
        z.K*(if high then d else 0)+z.N*(d*(h*W)-t*d+C*w-k*w^2)=
      z.fixedPart r L s q k p t C d +o.constant r L orientation d-(if high then z.K*d else 0)+
        o.coefficient z h r orientation d*W := by
  intro high orientation w
  by_cases hh : high
  · have sign : 0≤2*W-1 := by change 1/2<W at hh;linarith only [hh]
    cases o <;> simp only [ForestObservable.value,ForestObservable.constant,ForestObservable.coefficient,
      ForestRow.fixedPart,orientation,w,if_pos hh,abs_of_nonneg sign] <;> ring
  · have sign : 2*W-1≤0 := by change ¬1/2<W at hh;linarith only [le_of_not_gt hh]
    cases o <;> simp only [ForestObservable.value,ForestObservable.constant,ForestObservable.coefficient,
      ForestRow.fixedPart,orientation,w,if_neg hh,abs_of_nonpos sign] <;> ring

theorem scalar_price_interval {d W h q k t C α : ℝ} (hp : 0<h) (cell : CellBounds q k h t C α d W) :
    d/h≤W ∧ W≤min 1 ((α-d)/h) ∧
    (0<d → W≤(d*(h-t)+C*max 0 (q-d)-k*(max 0 (q-d))^2)/(d*h)) := by
  obtain ⟨_,_,_,one,flip,both,tail⟩:=cell
  refine ⟨(div_le_iff₀ hp).mpr (by simpa only [mul_comm h W] using flip),
    le_min one ((le_div_iff₀ hp).mpr (by linarith only [both,mul_comm W h])),?_⟩
  intro dp;apply (le_div_iff₀ (mul_pos dp hp)).mpr
  linarith only [tail,show W*(d*h)=d*h*W by ring]

/-- Endpoints used by the degree reader, including the zero-degree cell.
The last guard allows division by the degree only on a strictly positive
cell. The first three comparisons stay available at zero. -/
theorem endpoint_purchase {b a U d W h q k t C α : ℝ} (hp : 0<h) (cell : CellBounds q k h t C α d W)
    (test : (0≤a ∧ (b+a≤U ∨ b+a*((α-d)/h)≤U ∨ (W≤1/2 ∧ b+a/2≤U) ∨
            (0<d ∧ (d*h)*b+a*(d*(h-t)+C*max 0 (q-d)-k*(max 0 (q-d))^2)≤(d*h)*U))) ∨
      (a≤0 ∧ (b+a*(d/h)≤U ∨ (1/2≤W ∧ b+a/2≤U)))) :
    b+a*W≤U := by
  obtain ⟨lower,higher,buy⟩:=scalar_price_interval hp cell
  rcases test with ⟨apos,plain|upper|⟨low,half⟩|⟨dp,poly⟩⟩|⟨aneg,low|⟨high,half⟩⟩
  · linarith only [plain,mul_le_mul_of_nonneg_left (le_min_iff.mp higher).1 apos]
  · linarith only [upper,mul_le_mul_of_nonneg_left (le_min_iff.mp higher).2 apos]
  · linarith only [half,mul_le_mul_of_nonneg_left low apos]
  · have pos := mul_pos dp hp
    have e := (le_div_iff₀ pos).mp (buy dp)
    apply le_of_mul_le_mul_left (a:=d*h) _ pos
    linarith only [poly,show d*h*(b+a*W)=d*h*b+a*(W*(d*h)) by ring,mul_le_mul_of_nonneg_left e apos]
  · linarith only [low,mul_le_mul_of_nonpos_left lower aneg]
  · linarith only [half,mul_le_mul_of_nonpos_left high aneg]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.affine_forest_row
#print axioms SparseHalfSuite.Cuts.scalar_price_interval
#print axioms SparseHalfSuite.Cuts.endpoint_purchase
