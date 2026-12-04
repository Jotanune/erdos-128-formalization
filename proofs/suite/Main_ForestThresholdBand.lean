import Main_ForestNeighbourDomain
import Main_ForestOuterThreshold
namespace SparseHalfSuite.Cuts
open NeighbourExpressions
noncomputable section

def bandBottom : ℚ := 49/2000-1/(2:ℚ)^40
def bandTop : ℚ := 49/2000
def shiftedTarget : ℚ := 49/2000-1/(2:ℚ)^7000000

theorem shifted_in_band : bandBottom≤shiftedTarget ∧ shiftedTarget≤bandTop := by
  have cmp : (2:ℚ)^40≤(2:ℚ)^7000000:=pow_le_pow_right₀ (by norm_num) (by decide)
  have nz : 0<(2:ℚ)^40:=pow_pos (by decide) _
  exact ⟨sub_le_sub_left (one_div_le_one_div_of_le nz cmp) _,sub_le_self _ (one_div_nonneg.mpr (nz.trans_le cmp).le)⟩

def affineMix (z a b : ℚ) := (1-z)*a+z*b
def OuterRecord.jFloor (b : OuterRecord) (t u : ℚ) := min
  (affineMix b.zl (b.lowJ t) (b.other u)) (affineMix b.zh (b.lowJ t) (b.other u))
def OuterRecord.jRoof (b : OuterRecord) (t u : ℚ) :=
  let v:=4*u*(1-b.xl)^2
  max (affineMix b.zl v (b.highJ t)) (affineMix b.zh v (b.highJ t))
def OuterRecord.muFloor (b : OuterRecord) (t u : ℚ):=max (4*t) (b.jFloor t u/(1-b.xl)^2)
def OuterRecord.muRoof (b : OuterRecord) (t u : ℚ):=b.jRoof t u/(1-b.xh)^2

theorem interval_shore_energy (b : OuterRecord) {t v u : ℚ} (tv : t≤v) (vu : v≤u)
    (lo : 0≤b.zl) (order : b.zl≤b.zh) (hi : b.zh≤1) :
    b.jFloor t u≤b.corner v ∧ jHi b v≤b.jRoof t u ∧
    b.muFloor t u≤b.pureLow v ∧ b.pureHigh v≤b.muRoof t u := by
  have blend (z a c A C : ℚ) (z0 : 0≤z) (z1 : z≤1) (aa : a≤A) (cc : c≤C) :
      affineMix z a c≤affineMix z A C:=add_le_add (mul_le_mul_of_nonneg_left aa (sub_nonneg.mpr z1)) (mul_le_mul_of_nonneg_left cc z0)
  have small : b.lowJ t≤b.lowJ v := by
    unfold OuterRecord.lowJ;exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have other : b.other u≤b.other v:=by unfold OuterRecord.other;exact min_le_min_left _ (by linarith)
  have large : 4*v*(1-b.xl)^2≤4*u*(1-b.xl)^2:=mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have high : b.highJ v≤b.highJ t:=by unfold OuterRecord.highJ;exact min_le_min_left _ (by linarith)
  have floor : b.jFloor t u≤b.corner v:=min_le_min (blend _ _ _ _ _ lo (order.trans hi) small other)
    (blend _ _ _ _ _ (lo.trans order) hi small other)
  have roof : jHi b v≤b.jRoof t u:=max_le_max (blend _ _ _ _ _ lo (order.trans hi) large high)
    (blend _ _ _ _ _ (lo.trans order) hi large high)
  exact ⟨floor,roof,max_le_max (by linarith) (div_le_div_of_nonneg_right floor (sq_nonneg _)),
    div_le_div_of_nonneg_right roof (sq_nonneg _)⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.shifted_in_band
#print axioms SparseHalfSuite.Cuts.interval_shore_energy
