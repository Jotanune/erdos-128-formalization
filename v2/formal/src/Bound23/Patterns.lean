import Bound23.Patterns.Shelf000
import Bound23.Patterns.Shelf040
import Bound23.Patterns.Shelf080
import Bound23.Patterns.Shelf120
import Bound23.Patterns.Shelf160
import Bound23.Patterns.Shelf200
import Bound23.Patterns.Shelf240
import Bound23.Patterns.Shelf280
import Bound23.Patterns.Shelf320
import Bound23.Patterns.Shelf360
import Bound23.Patterns.Shelf400
import Bound23.Patterns.Shelf440
import Bound23.Patterns.Shelf480
import Bound23.Patterns.Shelf520
import Bound23.Patterns.Shelf560
import Bound23.Patterns.Shelf600
import Bound23.Patterns.Shelf640

namespace L128.Bound23.Bank
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false
def table : Library := (join 320 (join 160 (join 80 (join 40 shelf000 shelf040) (join 120 shelf080 shelf120)) (join 240 (join 200 shelf160 shelf200) (join 280 shelf240 shelf280))) (join 480 (join 400 (join 360 shelf320 shelf360) (join 440 shelf400 shelf440)) (join 560 (join 520 shelf480 shelf520) (join 600 shelf560 (join 640 shelf600 shelf640)))))
theorem table_ok : Good table := (node 320 (node 160 (node 80 (node 40 shelf000_ok shelf040_ok) (node 120 shelf080_ok shelf120_ok)) (node 240 (node 200 shelf160_ok shelf200_ok) (node 280 shelf240_ok shelf280_ok))) (node 480 (node 400 (node 360 shelf320_ok shelf360_ok) (node 440 shelf400_ok shelf440_ok)) (node 560 (node 520 shelf480_ok shelf520_ok) (node 600 shelf560_ok (node 640 shelf600_ok shelf640_ok)))))
end L128.Bound23.Bank
#print axioms L128.Bound23.Bank.table_ok
