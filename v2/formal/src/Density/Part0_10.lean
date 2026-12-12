import Density.Widths

/-! Finite charge table check, four initial positions. -/
namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem part0_10 :
    (s4_0.band.valid=true ∧ s4_0.head.tiles.size=177) ∧ s4_0.Cover false 10 56 :=
  band_part (by native_decide : partialBand s4_0 177 10 56=true)

end L128.Density.Data
#print axioms L128.Density.Data.part0_10
