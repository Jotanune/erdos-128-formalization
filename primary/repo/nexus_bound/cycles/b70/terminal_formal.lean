import Std
import Lean.Elab.BuiltinEvalCommand
import Lean.Data.Json.FromToJson

namespace B70Terminal

-- The mass and quota numerators use denominator d, and energy uses d².
-- The two ceilings are scaled by 12 * mass * d².
theorem clearedCenteredWithdrawalGap (mass quota energy : Int) :
    4 * (quota * quota * quota) -
        (12 * ((2 * quota - mass) * energy) +
          4 * ((mass - quota) * (mass - quota) * (mass - quota))) =
      (2 * quota - mass) *
        ((mass - 2 * quota) * (mass - 2 * quota) + 3 * (mass * mass) - 12 * energy) := by
  grind

-- Weighted Mantel supplies the hypothesis on energy in this arithmetic comparison.
theorem clearedCenteredWithdrawalImprovement (mass quota energy : Int)
    (hQuota : 0 < quota) (hMass : quota ≤ mass) (hMantel : 4 * energy ≤ mass * mass) :
    let direct := 4 * (quota * quota * quota)
    let withdrawal := 12 * ((2 * quota - mass) * energy) +
      4 * ((mass - quota) * (mass - quota) * (mass - quota))
    0 < mass ∧ min direct withdrawal - direct = min 0 (-(direct - withdrawal)) ∧
      (min direct withdrawal < direct ↔ mass < 2 * quota) := by
  let direct := 4 * (quota * quota * quota)
  let withdrawal := 12 * ((2 * quota - mass) * energy) +
    4 * ((mass - quota) * (mass - quota) * (mass - quota))
  change 0 < mass ∧ min direct withdrawal - direct = min 0 (-(direct - withdrawal)) ∧
    (min direct withdrawal < direct ↔ mass < 2 * quota)
  refine ⟨by omega, ?_⟩
  have hGap := clearedCenteredWithdrawalGap mass quota energy
  change direct - withdrawal = (2 * quota - mass) *
    ((mass - 2 * quota) * (mass - 2 * quota) + 3 * (mass * mass) - 12 * energy) at hGap
  have hSquare : (mass - 2 * quota) * (mass - 2 * quota) =
      (2 * quota - mass) * (2 * quota - mass) := by grind
  by_cases hRange : mass < 2 * quota
  · have hDiff : 0 < 2 * quota - mass := by omega
    have hPositiveSquare := Int.mul_pos hDiff hDiff
    rw [← hSquare] at hPositiveSquare
    have hBracket : 0 < (mass - 2 * quota) * (mass - 2 * quota) +
        3 * (mass * mass) - 12 * energy := by omega
    have hPositive := Int.mul_pos hDiff hBracket
    rw [← hGap] at hPositive
    have hBetter : withdrawal < direct := by omega
    rw [Int.min_eq_right (show withdrawal ≤ direct by omega),
      Int.min_eq_right (show -(direct - withdrawal) ≤ 0 by omega)]
    exact ⟨by omega, iff_of_true hBetter hRange⟩
  · have hNonneg := Int.mul_nonneg (show 0 ≤ mass - 2 * quota by omega)
        (show 0 ≤ mass - 2 * quota by omega)
    have hBracket : 0 ≤ (mass - 2 * quota) * (mass - 2 * quota) +
        3 * (mass * mass) - 12 * energy := by omega
    have hNonpos := Int.mul_le_mul_of_nonneg_right
      (show 2 * quota - mass ≤ 0 by omega) hBracket
    rw [Int.zero_mul, ← hGap] at hNonpos
    have hBetter : direct ≤ withdrawal := by omega
    rw [Int.min_eq_left hBetter,
      Int.min_eq_left (show 0 ≤ -(direct - withdrawal) by omega)]
    exact ⟨Int.sub_self direct, iff_of_false (by omega) hRange⟩

-- Conversion of the B09 constants to the common denominator 18800000.
theorem clearedB09Scaling :
    let denominator : Int := 18800000
    0 < denominator ∧
    47 * 800000 = 2 * denominator ∧
    400000 * 24957 = 531 * denominator ∧
    1000 * 2838800 = 151 * denominator ∧
    20000 * 3005180 = 3197 * denominator ∧
    10000 * 772680 = 411 * denominator ∧
    (800000 : Int) - 24957 = 775043 := by
  decide

-- The cut and density use denominator 18800000 * scale for positive scale.
theorem clearedB09ConstantCeiling (scale cut density : Int)
    (hDensity : density ≤ 3005180 * scale) (hCut : cut ≤ 775043 * scale) :
    3 * (density - 2838800 * scale) ≤ 20 * (24957 * scale) ∧
      20 * cut + 3 * (density - 2838800 * scale) ≤ 20 * (800000 * scale) := by
  omega

-- The top scalar density witnesses sharpness under the scalar guards.
theorem clearedB09ScalarSharpness (scale ceiling : Int)
    (hScale : 0 < scale) (hCeiling : 775043 * scale < ceiling)
    (hBCL : ceiling ≤ 800000 * scale) :
    2838800 * scale < 3005180 * scale ∧ 772680 * scale < ceiling ∧
      0 ≤ 800000 * scale - ceiling ∧
      20 * (800000 * scale - ceiling) < 3 * (3005180 * scale - 2838800 * scale) := by
  omega

end B70Terminal

run_cmd do
  let names := ["clearedCenteredWithdrawalGap", "clearedCenteredWithdrawalImprovement",
    "clearedB09Scaling", "clearedB09ConstantCeiling", "clearedB09ScalarSharpness"]
  let dependencies ← names.mapM fun name => do
    let found ← Lean.collectAxioms (.str (.str .anonymous "B70Terminal") name)
    return (name, Lean.toJson (found.map toString))
  let report := Lean.Json.mkObj [
    ("lean_version", Lean.toJson Lean.versionString),
    ("lean_commit", Lean.toJson Lean.githash),
    ("logical_dependencies", Lean.Json.mkObj dependencies)]
  Lean.logInfo m!"B70_TERMINAL_AUXILIARY {report.compress}"
