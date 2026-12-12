import Density.Widths

/-! Finite charge table check, four initial positions. -/
namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem part4_0 :
    (s4_4.band.valid=true ∧ s4_4.head.tiles.size=57) ∧ s4_4.Cover false 0 57 :=
  band_part (by native_decide : partialBand s4_4 57 0 57=true)

end L128.Density.Data
#print axioms L128.Density.Data.part4_0
