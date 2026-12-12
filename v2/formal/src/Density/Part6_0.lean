import Density.Widths

/-! Finite charge table check, four initial positions. -/
namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem part6_0 :
    (s4_6.band.valid=true ∧ s4_6.head.tiles.size=67) ∧ s4_6.Cover false 0 67 :=
  band_part (by native_decide : partialBand s4_6 67 0 67=true)

end L128.Density.Data
#print axioms L128.Density.Data.part6_0
