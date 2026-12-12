import Projection.Sorted.found00000
import Projection.Sorted.found00640
import Projection.Sorted.found01280
import Projection.Sorted.found01920
import Projection.Sorted.found02560
import Projection.Sorted.found03200
import Projection.Sorted.found03840
import Projection.Sorted.found04480
import Projection.Sorted.found05120
import Projection.Sorted.found05760
import Projection.Sorted.found06400
import Projection.Sorted.found07040
import Projection.Sorted.found07680
import Projection.Sorted.found08320
import Projection.Sorted.found08960
import Projection.Sorted.found09600
import Projection.Sorted.found10240
import Projection.Sorted.found10880
import Projection.Sorted.found11520
import Projection.Sorted.found12160

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

set_option Elab.async false
theorem provedT : traceT 0 12172 :=
  (Located.join (Located.join (Located.join (Located.join found00000 found00640) (Located.join found01280 (Located.join found01920 found02560))) (Located.join (Located.join found03200 found03840) (Located.join found04480 (Located.join found05120 found05760)))) (Located.join (Located.join (Located.join found06400 found07040) (Located.join found07680 (Located.join found08320 found08960))) (Located.join (Located.join found09600 found10240) (Located.join found10880 (Located.join found11520 found12160)))))
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.provedT
