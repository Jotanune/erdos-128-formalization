import Bound23.Schedules.Quotes0000
import Bound23.Schedules.Quotes0072
import Bound23.Schedules.Quotes0144
import Bound23.Schedules.Quotes0216
import Bound23.Schedules.Quotes0288
import Bound23.Schedules.Quotes0360
import Bound23.Schedules.Quotes0432
import Bound23.Schedules.Quotes0504
import Bound23.Schedules.Quotes0576
import Bound23.Schedules.Quotes0648
import Bound23.Schedules.Quotes0720
import Bound23.Schedules.Quotes0792
import Bound23.Schedules.Quotes0864
import Bound23.Schedules.Quotes0936
import Bound23.Schedules.Quotes1008
import Bound23.Schedules.Quotes1080
import Bound23.Schedules.Quotes1152
import Bound23.Schedules.Quotes1224
import Bound23.Schedules.Quotes1296
import Bound23.Schedules.Quotes1368
import Bound23.Schedules.Quotes1440
import Bound23.Schedules.Quotes1512
import Bound23.Schedules.Quotes1584
import Bound23.Schedules.Quotes1656
import Bound23.Schedules.Quotes1728
import Bound23.Schedules.Quotes1800
import Bound23.Schedules.Quotes1872
import Bound23.Schedules.Quotes1944
import Bound23.Schedules.Quotes2016
import Bound23.Schedules.Quotes2088
import Bound23.Schedules.Quotes2160
import Bound23.Schedules.Quotes2232
import Bound23.Schedules.Quotes2304
import Bound23.Schedules.Quotes2376
import Bound23.Schedules.Quotes2448
import Bound23.Schedules.Quotes2520
import Bound23.Schedules.Quotes2592
import Bound23.Schedules.Quotes2664
import Bound23.Schedules.Quotes2736
import Bound23.Schedules.Quotes2808
import Bound23.Schedules.Quotes2880
import Bound23.Schedules.Quotes2952
import Bound23.Schedules.Quotes3024
import Bound23.Schedules.Quotes3096
import Bound23.Schedules.Quotes3168
import Bound23.Schedules.Quotes3240
import Bound23.Schedules.Quotes3312
import Bound23.Schedules.Quotes3384
import Bound23.Schedules.Quotes3456
import Bound23.Schedules.Quotes3528
import Bound23.Schedules.Quotes3600
import Bound23.Schedules.Quotes3672

namespace L128.Bound23
set_option maxRecDepth 36000
set_option maxHeartbeats 8000000
def direct : List Rule := Quotes0000.rules ++
  Quotes0072.rules ++
  Quotes0144.rules ++
  Quotes0216.rules ++
  Quotes0288.rules ++
  Quotes0360.rules ++
  Quotes0432.rules ++
  Quotes0504.rules ++
  Quotes0576.rules ++
  Quotes0648.rules ++
  Quotes0720.rules ++
  Quotes0792.rules ++
  Quotes0864.rules ++
  Quotes0936.rules ++
  Quotes1008.rules ++
  Quotes1080.rules ++
  Quotes1152.rules ++
  Quotes1224.rules ++
  Quotes1296.rules ++
  Quotes1368.rules ++
  Quotes1440.rules ++
  Quotes1512.rules ++
  Quotes1584.rules ++
  Quotes1656.rules ++
  Quotes1728.rules ++
  Quotes1800.rules ++
  Quotes1872.rules ++
  Quotes1944.rules ++
  Quotes2016.rules ++
  Quotes2088.rules ++
  Quotes2160.rules ++
  Quotes2232.rules ++
  Quotes2304.rules ++
  Quotes2376.rules ++
  Quotes2448.rules ++
  Quotes2520.rules ++
  Quotes2592.rules ++
  Quotes2664.rules ++
  Quotes2736.rules ++
  Quotes2808.rules ++
  Quotes2880.rules ++
  Quotes2952.rules ++
  Quotes3024.rules ++
  Quotes3096.rules ++
  Quotes3168.rules ++
  Quotes3240.rules ++
  Quotes3312.rules ++
  Quotes3384.rules ++
  Quotes3456.rules ++
  Quotes3528.rules ++
  Quotes3600.rules ++
  Quotes3672.rules
theorem direct_size : direct.length = 3730 := by
  simp only [direct,List.length_append,Quotes0000.size,Quotes0072.size,Quotes0144.size,Quotes0216.size,Quotes0288.size,Quotes0360.size,Quotes0432.size,Quotes0504.size,Quotes0576.size,Quotes0648.size,Quotes0720.size,Quotes0792.size,Quotes0864.size,Quotes0936.size,Quotes1008.size,Quotes1080.size,Quotes1152.size,Quotes1224.size,Quotes1296.size,Quotes1368.size,Quotes1440.size,Quotes1512.size,Quotes1584.size,Quotes1656.size,Quotes1728.size,Quotes1800.size,Quotes1872.size,Quotes1944.size,Quotes2016.size,Quotes2088.size,Quotes2160.size,Quotes2232.size,Quotes2304.size,Quotes2376.size,Quotes2448.size,Quotes2520.size,Quotes2592.size,Quotes2664.size,Quotes2736.size,Quotes2808.size,Quotes2880.size,Quotes2952.size,Quotes3024.size,Quotes3096.size,Quotes3168.size,Quotes3240.size,Quotes3312.size,Quotes3384.size,Quotes3456.size,Quotes3528.size,Quotes3600.size,Quotes3672.size]
theorem direct_ok {q : Rule} (h : q ∈ direct) : q.test = true := by
  have H : direct.all Rule.test = true := by
    simp only [direct,List.all_append,Quotes0000.checked,Quotes0072.checked,Quotes0144.checked,Quotes0216.checked,Quotes0288.checked,Quotes0360.checked,Quotes0432.checked,Quotes0504.checked,Quotes0576.checked,Quotes0648.checked,Quotes0720.checked,Quotes0792.checked,Quotes0864.checked,Quotes0936.checked,Quotes1008.checked,Quotes1080.checked,Quotes1152.checked,Quotes1224.checked,Quotes1296.checked,Quotes1368.checked,Quotes1440.checked,Quotes1512.checked,Quotes1584.checked,Quotes1656.checked,Quotes1728.checked,Quotes1800.checked,Quotes1872.checked,Quotes1944.checked,Quotes2016.checked,Quotes2088.checked,Quotes2160.checked,Quotes2232.checked,Quotes2304.checked,Quotes2376.checked,Quotes2448.checked,Quotes2520.checked,Quotes2592.checked,Quotes2664.checked,Quotes2736.checked,Quotes2808.checked,Quotes2880.checked,Quotes2952.checked,Quotes3024.checked,Quotes3096.checked,Quotes3168.checked,Quotes3240.checked,Quotes3312.checked,Quotes3384.checked,Quotes3456.checked,Quotes3528.checked,Quotes3600.checked,Quotes3672.checked,Bool.and_true]
  exact List.all_eq_true.mp H _ h
end L128.Bound23
#print axioms L128.Bound23.direct_size
#print axioms L128.Bound23.direct_ok
