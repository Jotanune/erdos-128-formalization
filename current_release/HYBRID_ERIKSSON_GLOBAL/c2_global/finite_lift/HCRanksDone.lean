import RankBankAt0N360
import RankBankAt360N180
import RankBankAt540N180
import CoverageGlue

namespace HybridFiniteLift.HC

private theorem past540 : ∀ j : Fin 540, rankCorrect (0+j.val) :=
  Catalogue.joinRange (P := rankCorrect) 0 360 180 okRankBankAt0N360 okRankBankAt360N180

theorem allRankWords (r : Fin 720) : rankCorrect r.val := by
  have full := Catalogue.joinRange (P := rankCorrect) 0 540 180 past540 okRankBankAt540N180 r
  simpa only [Nat.zero_add] using full

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.allRankWords
