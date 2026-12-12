import Accord.Runs000
import Accord.Runs024
import Accord.Runs048
import Accord.Runs072
import Accord.Runs096
import Accord.Runs120
import Accord.Runs144
import Accord.Runs168
import Accord.Runs192
import Accord.Runs216
import Accord.Runs240
import Accord.Runs264
import Accord.Runs288
import Accord.Runs312
import Accord.Runs336
import Accord.Runs360
import Accord.Runs384
import Accord.Runs408
namespace L128.Bound23.Lanes.Accord
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem archive_valid : archive.Valid := Board.full (b:=archive) (Board.append (b:=archive) (j:=0) (u:=216) (v:=194) (Board.append (b:=archive) (j:=0) (u:=96) (v:=120) (Board.append (b:=archive) (j:=0) (u:=48) (v:=48) (Board.append (b:=archive) (j:=0) (u:=24) (v:=24) batch0 batch24) (Board.append (b:=archive) (j:=48) (u:=24) (v:=24) batch48 batch72)) (Board.append (b:=archive) (j:=96) (u:=48) (v:=72) (Board.append (b:=archive) (j:=96) (u:=24) (v:=24) batch96 batch120) (Board.append (b:=archive) (j:=144) (u:=24) (v:=48) batch144 (Board.append (b:=archive) (j:=168) (u:=24) (v:=24) batch168 batch192)))) (Board.append (b:=archive) (j:=216) (u:=96) (v:=98) (Board.append (b:=archive) (j:=216) (u:=48) (v:=48) (Board.append (b:=archive) (j:=216) (u:=24) (v:=24) batch216 batch240) (Board.append (b:=archive) (j:=264) (u:=24) (v:=24) batch264 batch288)) (Board.append (b:=archive) (j:=312) (u:=48) (v:=50) (Board.append (b:=archive) (j:=312) (u:=24) (v:=24) batch312 batch336) (Board.append (b:=archive) (j:=360) (u:=24) (v:=26) batch360 (Board.append (b:=archive) (j:=384) (u:=24) (v:=2) batch384 batch408)))))
end L128.Bound23.Lanes.Accord
#print axioms L128.Bound23.Lanes.Accord.archive_valid
