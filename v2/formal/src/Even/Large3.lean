import Even.Rows
import Even.Rows3By0
import Even.Rows3By28
import Even.Rows3By56
import Even.Rows3By84
import Even.Rows3By112
import Even.Rows3By140
import Even.Rows3By168
namespace L128.Bound23.Even
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem good3 : k3.Valid := Kernel.joined (a:=k3) (f:=f3) (Kernel.more (a:=k3) (f:=f3) (i:=0) (m:=168) (n:=9) (Kernel.more (a:=k3) (f:=f3) (i:=0) (m:=140) (n:=28) (Kernel.more (a:=k3) (f:=f3) (i:=0) (m:=112) (n:=28) (Kernel.more (a:=k3) (f:=f3) (i:=0) (m:=84) (n:=28) (Kernel.more (a:=k3) (f:=f3) (i:=0) (m:=56) (n:=28) (Kernel.more (a:=k3) (f:=f3) (i:=0) (m:=28) (n:=28) rows3by0 rows3by28) rows3by56) rows3by84) rows3by112) rows3by140) rows3by168) (by change 0 < 177; decide)
end L128.Bound23.Even
#print axioms L128.Bound23.Even.good3
