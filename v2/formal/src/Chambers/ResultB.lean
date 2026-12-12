import Chambers.ReadB0
import Chambers.ReadB8
import Chambers.ReadB16
import Chambers.ReadB24
import Chambers.ReadB32
import Chambers.ReadB40
import Chambers.ReadB48
import Chambers.ReadB56
import Chambers.ReadB64
import Chambers.ReadB72
import Chambers.ReadB80
import Chambers.ReadB88
import Chambers.ReadB96
import Chambers.ReadB104
import Chambers.ReadB112
import Chambers.ReadB120
import Chambers.ReadB128
import Chambers.ReadB136
import Chambers.ReadB144
import Chambers.ReadB152
import Chambers.BookB
namespace L128.Bound23.Price.Chambers
open Lanes
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 262144
universe u
theorem accountB : Accounts Atlas.page true binB scaleB entriesB 0 154 :=
  (((((((((((((((((((costB0.join costB8).join costB16).join costB24).join costB32).join costB40).join costB48).join costB56).join costB64).join costB72).join costB80).join costB88).join costB96).join costB104).join costB112).join costB120).join costB128).join costB136).join costB144).join costB152)
theorem portfolioB : Paid.{u} West.slab entriesB :=
  closureB Atlas.complete certifiedB accountB sizeB
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.portfolioB
