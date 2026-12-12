import Density.Widths

/-! Finite charge table check, four initial positions. -/
namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem part2_0 :
    (s4_2.band.valid=true ∧ s4_2.head.tiles.size=46) ∧ s4_2.Cover false 0 46 :=
  band_part (by native_decide : partialBand s4_2 46 0 46=true)

end L128.Density.Data
#print axioms L128.Density.Data.part2_0
