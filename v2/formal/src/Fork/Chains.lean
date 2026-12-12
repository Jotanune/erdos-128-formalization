import Fork.Chains.M000
import Fork.Chains.M004
import Fork.Chains.M008
import Fork.Chains.M012
import Fork.Chains.M016
import Fork.Chains.M020
import Fork.Chains.M024
import Fork.Chains.M028
import Fork.Chains.M032
import Fork.Chains.M036
import Fork.Chains.M040
import Fork.Chains.M044
import Fork.Chains.M048
import Fork.Chains.M052
import Fork.Chains.M056
import Fork.Chains.M060
import Fork.Chains.M064
import Fork.Chains.M068
import Fork.Chains.M072
import Fork.Chains.M076
import Fork.Chains.M080
import Fork.Chains.M084
import Fork.Chains.M088
import Fork.Chains.M092
import Fork.Chains.M096
import Fork.Chains.M100
import Fork.Chains.M104
import Fork.Chains.M108
import Fork.Chains.M112

namespace L128.Bound23.Price.Fork.Chains
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
theorem complete (bcl : Selection.Partitions.{u}) : Span.{u} Lower.slab lowerRows 0 342 :=
  (concat (by decide) (by decide) (concat (by decide) (by decide) (concat (by decide) (by decide) (concat (by decide) (by decide) (paidM000 bcl) (concat (by decide) (by decide) (paidM004 bcl) (paidM008 bcl))) (concat (by decide) (by decide) (concat (by decide) (by decide) (paidM012 bcl) (paidM016 bcl)) (concat (by decide) (by decide) (paidM020 bcl) (paidM024 bcl)))) (concat (by decide) (by decide) (concat (by decide) (by decide) (paidM028 bcl) (concat (by decide) (by decide) (paidM032 bcl) (paidM036 bcl))) (concat (by decide) (by decide) (concat (by decide) (by decide) (paidM040 bcl) (paidM044 bcl)) (concat (by decide) (by decide) (paidM048 bcl) (paidM052 bcl))))) (concat (by decide) (by decide) (concat (by decide) (by decide) (concat (by decide) (by decide) (paidM056 bcl) (concat (by decide) (by decide) (paidM060 bcl) (paidM064 bcl))) (concat (by decide) (by decide) (concat (by decide) (by decide) (paidM068 bcl) (paidM072 bcl)) (concat (by decide) (by decide) (paidM076 bcl) (paidM080 bcl)))) (concat (by decide) (by decide) (concat (by decide) (by decide) (concat (by decide) (by decide) (paidM084 bcl) (paidM088 bcl)) (concat (by decide) (by decide) (paidM092 bcl) (paidM096 bcl))) (concat (by decide) (by decide) (concat (by decide) (by decide) (paidM100 bcl) (paidM104 bcl)) (concat (by decide) (by decide) (paidM108 bcl) (paidM112 bcl))))))
#print axioms complete
end L128.Bound23.Price.Fork.Chains
