import Main_ColoredGramOrbit0000
import Main_ColoredGramOrbit0016
import Main_ColoredGramOrbit0048
import Main_ColoredGramOrbit0112
import Main_ColoredGramOrbit0198
import Main_ColoredGramOrbit0289
import Main_ColoredGramOrbit0379
import Main_ColoredGramOrbit0529
import Main_ColoredGramOrbit0652
import Main_ColoredGramOrbit0780
import Main_ColoredGramOrbit0909
import Main_ColoredAllOrbitRows
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger
theorem all_gram_prices (cols:Array Column) (parsed:plainColumns=some cols):
    ∀ k:Fin 1031,∃ c,cols[k.val]?=some c ∧ gramAtlas.matches (archive.plain k) c=true:=
  full_table cols (fun k c=>gramAtlas.matches (archive.plain k) c) gramAtlas.block [16,32,64,86,91,90,150,123,128,129,122] (by decide)
    ⟨orbit_0000,orbit_0016,orbit_0048,orbit_0112,orbit_0198,orbit_0289,orbit_0379,orbit_0529,orbit_0652,orbit_0780,orbit_0909,True.intro⟩
    (gram_table_read gramAtlas cols parsed)
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.all_gram_prices
