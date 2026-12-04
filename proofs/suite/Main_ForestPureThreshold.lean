import Main_ForestThresholdBand
namespace SparseHalfSuite.Cuts
open NeighbourExpressions
noncomputable section

def OuterRecord.pureBand (b : OuterRecord) (t u : ℚ) : Bool:=
  let lo:=b.muFloor t u
  let hi:=b.muRoof t u
  decide (0≤t ∧ 1/3≤b.xl ∧ b.xl≤b.xh ∧ b.xh≤1/2 ∧ 0≤b.zl ∧ b.zl≤b.zh ∧ b.zh≤1 ∧ 0≤b.highJ u ∧
    hi-4*t+(4*u+hi)^2/(1+4*t)<(2*lo)^2 ∧ b.xh*(1-b.xh)*hi<t)

theorem pure_band_sound (b : OuterRecord) {t v u : ℚ} (tv : t≤v) (vu : v≤u)
    (test : b.pureBand t u=true) : b.pureTest v=true := by
  obtain ⟨tp,x0,xx,x3,z0,zz,z3,top,gap,pay⟩:=of_decide_eq_true test
  obtain ⟨_,_,lower,upper⟩:=interval_shore_energy b tv vu z0 zz z3
  have vp:=tp.trans tv
  have cap : 0≤b.highJ v:=top.trans (min_le_min_left _ (sub_le_sub_left vu _))
  have pure : 0≤b.pureHigh v:=by
    unfold OuterRecord.pureHigh
    apply div_nonneg _ (sq_nonneg _)
    apply le_trans _ (le_max_left _ _)
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (zz.trans z3)) (mul_nonneg (by linarith) (sq_nonneg _))) (mul_nonneg z0 cap)
  have low : 0≤b.muFloor t u:=(show 0≤4*t by linarith).trans (le_max_left _ _)
  have sq : (4*v+b.pureHigh v)^2≤(4*u+b.muRoof t u)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have frac : (4*v+b.pureHigh v)^2/(1+4*v)≤(4*u+b.muRoof t u)^2/(1+4*t) :=
    div_le_div₀ (sq_nonneg _) sq (by linarith) (by linarith)
  have cmp : (2*b.muFloor t u)^2≤(2*b.pureLow v)^2:=pow_le_pow_left₀ (by linarith) (by linarith) 2
  have prod : b.xh*(1-b.xh)*b.pureHigh v≤b.xh*(1-b.xh)*b.muRoof t u:=
    mul_le_mul_of_nonneg_left upper (mul_nonneg (by linarith) (by linarith))
  exact decide_eq_true ⟨vp,x0,x3,z0,z3,(by linarith only [frac,gap,cmp,upper,tv]),prod.trans_lt (pay.trans_le tv)⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.pure_band_sound
