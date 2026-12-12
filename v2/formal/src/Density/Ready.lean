import Density.GramCheck
import Density.SixCheck
import Density.Part0_0
import Density.Part0_10
import Density.Part0_66
import Density.Part0_122
import Density.Part1_0
import Density.Part2_0
import Density.Part3_0
import Density.Part4_0
import Density.Part5_0
import Density.Part6_0

/-! Discharge all matrix, tariff, mask, scale and cache conditions for the literal data. -/
namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem firstFour : s4_0.Good false :=
  band_accept part0_0.1 (((part0_0.2.join part0_10.2).join part0_66.2).join part0_122.2)

theorem four_ok : p4.Good false := by
  apply shelves_good
  simp only [ss4,List.mem_cons,List.not_mem_nil,or_false]
  intro b hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact firstFour
  · exact band_accept part1_0.1 part1_0.2
  · exact band_accept part2_0.1 part2_0.2
  · exact band_accept part3_0.1 part3_0.2
  · exact band_accept part4_0.1 part4_0.2
  · exact band_accept part5_0.1 part5_0.2
  · exact band_accept part6_0.1 part6_0.2

theorem checked : witness.Ready :=
  ⟨gram_ready.1,gram_ready.2.1,gram_ready.2.2.1,gram_ready.2.2.2,four_ok,six_ok⟩

end L128.Density.Data
#print axioms L128.Density.Data.checked
