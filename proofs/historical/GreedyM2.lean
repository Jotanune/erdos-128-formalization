import GreedyM2Part0
import GreedyM2Part1
import GreedyM2Part2
import GreedyM2Part3
set_option maxRecDepth 20000
namespace GreedyM2
open SpectralReplay
def proposals := part0 ++ (part1 ++ (part2 ++ part3))
theorem trajectory : checked graph 2 proposals 102573094978031 5000000000000000 = true := by
  exact assemble graph 2 part0 part1 part2 part3 state1 state2 state3 state4 _ _ (by decide +kernel) segment0 segment1 segment2 segment3 (by decide +kernel)
#print axioms trajectory
end GreedyM2

