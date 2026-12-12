import Density.Widths

/-! Finite charge table check, four initial positions. -/
namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem part3_0 :
    (s4_3.band.valid=true ∧ s4_3.head.tiles.size=110) ∧ s4_3.Cover false 0 110 :=
  band_part (by native_decide : partialBand s4_3 110 0 110=true)

end L128.Density.Data
#print axioms L128.Density.Data.part3_0
