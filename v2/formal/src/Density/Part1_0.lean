import Density.Widths

/-! Finite charge table check, four initial positions. -/
namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem part1_0 :
    (s4_1.band.valid=true ∧ s4_1.head.tiles.size=70) ∧ s4_1.Cover false 0 70 :=
  band_part (by native_decide : partialBand s4_1 70 0 70=true)

end L128.Density.Data
#print axioms L128.Density.Data.part1_0
