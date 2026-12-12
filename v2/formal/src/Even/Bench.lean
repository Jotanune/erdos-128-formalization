import Even.Fast
import Even.Perms
import Even.Family
import Even.Targets
import HostData.EightBase
namespace L128.Bound23.Even
open Host Host.Plain
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def accepts (i n : Nat) := fast book8 perms d0 d2 d4 d6 targets i n

theorem append_hosts {m n : Nat} (a : accepts 0 m = true) (b : accepts m n = true) :
    accepts 0 (m+n) = true := by
  have E := checkHosts_more (i:=0) (m:=m) (n:=n) (fast_sound a) (by rw [zero_add]; exact fast_sound b)
  simpa only [checkHosts,accepts,fast,compressed] using E
end L128.Bound23.Even
#print axioms L128.Bound23.Even.append_hosts
