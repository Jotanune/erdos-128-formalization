import Even.Rows
import Even.Rows6By0
import Even.Rows6By72
namespace L128.Bound23.Even
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem good6 : k6.Valid := Kernel.joined (a:=k6) (f:=f6) (Kernel.more (a:=k6) (f:=f6) (i:=0) (m:=72) (n:=38) rows6by0 rows6by72) (by change 0 < 110; decide)
end L128.Bound23.Even
#print axioms L128.Bound23.Even.good6
