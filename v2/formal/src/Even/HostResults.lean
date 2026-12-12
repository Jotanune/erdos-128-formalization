import Even.Range000
import Even.Range014
import Even.Range028
import Even.Range042
import Even.Range056
import Even.Range070
import Even.Range084
import Even.Range098
import Even.Range112
import Even.Range126
import Even.Range140
import Even.Range154
import Even.Range168
import Even.Range182
import Even.Range196
import Even.Range210
import Even.Range224
import Even.Range238
import Even.Range252
import Even.Range266
import Even.Range280
import Even.Range294
import Even.Range308
import Even.Range322
import Even.Range336
import Even.Range350
import Even.Range364
import Even.Range378
import Even.Range392
import Even.Range406
namespace L128.Bound23.Even
open Host Host.Plain
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem completed : accepts 0 410 = true :=
  (append_hosts (m:=406) (n:=4) (append_hosts (m:=392) (n:=14) (append_hosts (m:=378) (n:=14) (append_hosts (m:=364) (n:=14) (append_hosts (m:=350) (n:=14) (append_hosts (m:=336) (n:=14) (append_hosts (m:=322) (n:=14) (append_hosts (m:=308) (n:=14) (append_hosts (m:=294) (n:=14) (append_hosts (m:=280) (n:=14) (append_hosts (m:=266) (n:=14) (append_hosts (m:=252) (n:=14) (append_hosts (m:=238) (n:=14) (append_hosts (m:=224) (n:=14) (append_hosts (m:=210) (n:=14) (append_hosts (m:=196) (n:=14) (append_hosts (m:=182) (n:=14) (append_hosts (m:=168) (n:=14) (append_hosts (m:=154) (n:=14) (append_hosts (m:=140) (n:=14) (append_hosts (m:=126) (n:=14) (append_hosts (m:=112) (n:=14) (append_hosts (m:=98) (n:=14) (append_hosts (m:=84) (n:=14) (append_hosts (m:=70) (n:=14) (append_hosts (m:=56) (n:=14) (append_hosts (m:=42) (n:=14) (append_hosts (m:=28) (n:=14) (append_hosts (m:=14) (n:=14) range_0 range_14) range_28) range_42) range_56) range_70) range_84) range_98) range_112) range_126) range_140) range_154) range_168) range_182) range_196) range_210) range_224) range_238) range_252) range_266) range_280) range_294) range_308) range_322) range_336) range_350) range_364) range_378) range_392) range_406)

theorem checked_hosts : checkHosts book8 perms d0 d2 d4 d6 targets 0 book8.size = true :=
  fast_sound completed
end L128.Bound23.Even
#print axioms L128.Bound23.Even.completed
#print axioms L128.Bound23.Even.checked_hosts
