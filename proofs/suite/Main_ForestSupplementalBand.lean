import Main_ForestExtraPure000
import Main_ForestExtraPure001
import Main_ForestExtraPure002
import Main_ForestExtraPure003
import Main_ForestExtraPure004
import Main_ForestExtraPure005
import Main_ForestExtraPure006
import Main_ForestExtraPure007
import Main_ForestExtraPure008
import Main_ForestExtraPure009
import Main_ForestExtraPure010
import Main_ForestExtraPure011
import Main_ForestExtraPure012
import Main_ForestExtraPure013
import Main_ForestExtraPure014
import Main_ForestExtraPure015
import Main_ForestExtraPure016
import Main_ForestExtraPure017
import Main_ForestExtraPure018
import Main_ForestExtraPure019
import Main_ForestExtraPure020
import Main_ForestExtraPure021
import Main_ForestExtraPure022
import Main_ForestExtraPure023
import Main_ForestExtraPure024
import Main_ForestExtraPure025
import Main_ForestExtraPure026
import Main_ForestExtraPure027
import Main_ForestExtraPure028
import Main_ForestExtraPure029
import Main_ForestExtraPure030
import Main_ForestExtraPure031
import Main_ForestExtraPure032
import Main_ForestExtraPure033
import Main_ForestExtraPure034
import Main_ForestExtraPure035
import Main_ForestExtraPure036
import Main_ForestExtraPure037
import Main_ForestExtraPure038
import Main_ForestExtraPure039
import Main_ForestExtraPure040
import Main_ForestExtraPure041
import Main_ForestBandCertificates
namespace SparseHalfSuite.Cuts
open Forest Minimum
def supplementalRecords : List (OuterRecord × PureTree):=ExtraPure000.records ++ ExtraPure001.records ++ ExtraPure002.records ++ ExtraPure003.records ++ ExtraPure004.records ++ ExtraPure005.records ++ ExtraPure006.records ++ ExtraPure007.records ++ ExtraPure008.records ++ ExtraPure009.records ++ ExtraPure010.records ++ ExtraPure011.records ++ ExtraPure012.records ++ ExtraPure013.records ++ ExtraPure014.records ++ ExtraPure015.records ++ ExtraPure016.records ++ ExtraPure017.records ++ ExtraPure018.records ++ ExtraPure019.records ++ ExtraPure020.records ++ ExtraPure021.records ++ ExtraPure022.records ++ ExtraPure023.records ++ ExtraPure024.records ++ ExtraPure025.records ++ ExtraPure026.records ++ ExtraPure027.records ++ ExtraPure028.records ++ ExtraPure029.records ++ ExtraPure030.records ++ ExtraPure031.records ++ ExtraPure032.records ++ ExtraPure033.records ++ ExtraPure034.records ++ ExtraPure035.records ++ ExtraPure036.records ++ ExtraPure037.records ++ ExtraPure038.records ++ ExtraPure039.records ++ ExtraPure040.records ++ ExtraPure041.records
theorem supplemental_checked : supplementalRecords.all (fun p=>p.2.check p.1)=true := by
  simp only [supplementalRecords,List.all_append,ExtraPure000.all_checked,ExtraPure001.all_checked,ExtraPure002.all_checked,ExtraPure003.all_checked,ExtraPure004.all_checked,ExtraPure005.all_checked,ExtraPure006.all_checked,ExtraPure007.all_checked,ExtraPure008.all_checked,ExtraPure009.all_checked,ExtraPure010.all_checked,ExtraPure011.all_checked,ExtraPure012.all_checked,ExtraPure013.all_checked,ExtraPure014.all_checked,ExtraPure015.all_checked,ExtraPure016.all_checked,ExtraPure017.all_checked,ExtraPure018.all_checked,ExtraPure019.all_checked,ExtraPure020.all_checked,ExtraPure021.all_checked,ExtraPure022.all_checked,ExtraPure023.all_checked,ExtraPure024.all_checked,ExtraPure025.all_checked,ExtraPure026.all_checked,ExtraPure027.all_checked,ExtraPure028.all_checked,ExtraPure029.all_checked,ExtraPure030.all_checked,ExtraPure031.all_checked,ExtraPure032.all_checked,ExtraPure033.all_checked,ExtraPure034.all_checked,ExtraPure035.all_checked,ExtraPure036.all_checked,ExtraPure037.all_checked,ExtraPure038.all_checked,ExtraPure039.all_checked,ExtraPure040.all_checked,ExtraPure041.all_checked,Bool.and_self]
def SupplementalBand (box : Box) : Prop:=∃ b tr,(b,tr)∈supplementalRecords ∧ BoxWithin box b.box
theorem supplemental_band_sound {box : Box} (w : SupplementalBand box) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : MixedBox T box := by
  obtain ⟨b,tr,member,sub⟩:=w;intro x z i L point phys pure neigh
  exact pure_subdivision_sound tr b (List.all_eq_true.mp supplemental_checked _ member) lo hi x z i L (inherits_box sub point) phys pure neigh
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.supplemental_checked
#print axioms SparseHalfSuite.Cuts.supplemental_band_sound
