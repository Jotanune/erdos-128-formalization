import Main_ForestOuterTable
import Main_ForestPureCorners
namespace SparseHalfSuite.Cuts
open Forest
noncomputable section

def OuterRecord.pureHigh (b : OuterRecord) (T : ℚ) :=
  let v := 4*T*(1-b.xl)^2
  let u := b.highJ T
  max ((1-b.zl)*v+b.zl*u) ((1-b.zh)*v+b.zh*u)/(1-b.xh)^2
def OuterRecord.pureLow (b : OuterRecord) (T : ℚ) := max (4*T) (b.corner T/(1-b.xl)^2)
def OuterRecord.pureTest (b : OuterRecord) (T : ℚ) : Bool := decide (
  0≤T ∧ 1/3≤b.xl ∧ b.xh≤1/2 ∧ 0≤b.zl ∧ b.zh≤1 ∧
  b.pureHigh T-4*T+(4*T+b.pureHigh T)^2/(1+4*T)<(2*b.pureLow T)^2 ∧
  b.xh*(1-b.xh)*b.pureHigh T<T)

theorem pure_low_cast (b : OuterRecord) (T : ℚ) :
    (b.pureLow T:ℝ)=max (4*(T:ℝ)) (cornerJ T b.xh b.zl b.zh/(1-(b.xl:ℝ))^2) := by
  unfold OuterRecord.pureLow;push_cast;rw [record_corner_cast]

theorem pure_high_cast (b : OuterRecord) (T : ℚ) :
    (b.pureHigh T:ℝ)=cornerUpper T b.xl b.zl b.zh/(1-(b.xh:ℝ))^2 := by
  dsimp only [OuterRecord.pureHigh,OuterRecord.highJ,cornerUpper]
  push_cast;simp only [cast_qEnvelope]

theorem pure_record_excludes (b : OuterRecord) (T : ℚ) (ok : b.pureTest T=true)
    {x z i L : ℝ} (point : InBox (coord4 x z i L) b.box)
    (phys : ForestOuter T x z i L) : ¬PureOuter T x z := by
  intro pure
  have xspan := point 0;have zspan := point 1
  change (b.xl:ℝ)≤x ∧ x≤b.xh at xspan
  change (b.zl:ℝ)≤z ∧ z≤b.zh at zspan
  obtain ⟨tp,x0,x3,z0,z3,gap,bad⟩:=of_decide_eq_true ok
  have guard : (b.pureHigh T:ℝ)-4*(T:ℝ)+(4*(T:ℝ)+(b.pureHigh T:ℝ))^2/(1+4*(T:ℝ))<(2*(b.pureLow T:ℝ))^2 := by exact_mod_cast gap
  have opposite : (b.xh:ℝ)*(1-(b.xh:ℝ))*(b.pureHigh T:ℝ)<(T:ℝ) := by exact_mod_cast bad
  rw [pure_high_cast,pure_low_cast] at guard;rw [pure_high_cast] at opposite
  exact opposite.not_ge (pure_corner_excludes phys pure (by exact_mod_cast tp)
    (by rw [←show ((1/3:ℚ):ℝ)=1/3 by norm_num];exact Rat.cast_le.mpr x0) xspan.1 xspan.2
    (by rw [←show ((1/2:ℚ):ℝ)=1/2 by norm_num];exact Rat.cast_le.mpr x3)
    ((by exact_mod_cast z0 : (0:ℝ)≤b.zl).trans zspan.1) zspan.1 zspan.2
    (zspan.2.trans (by exact_mod_cast z3)) guard)
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.pure_low_cast
#print axioms SparseHalfSuite.Cuts.pure_high_cast
#print axioms SparseHalfSuite.Cuts.pure_record_excludes
