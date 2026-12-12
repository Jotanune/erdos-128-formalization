import Density.Widths

/-! Finite charge table check, four initial positions. -/
namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem part5_0 :
    (s4_5.band.valid=true ∧ s4_5.head.tiles.size=81) ∧ s4_5.Cover false 0 81 :=
  band_part (by native_decide : partialBand s4_5 81 0 81=true)

end L128.Density.Data
#print axioms L128.Density.Data.part5_0
