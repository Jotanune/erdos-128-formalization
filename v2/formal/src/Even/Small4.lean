import Even.Binary
namespace L128.Bound23.Even
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def k4 : Kernel := kernelData% "data/even/k4.bin"
def f4 : Factor := factorData% "data/even/f4.bin"
theorem good4 : k4.Valid := Kernel.success_sound (f:=f4) (by native_decide)
def k5 : Kernel := kernelData% "data/even/k5.bin"
def f5 : Factor := factorData% "data/even/f5.bin"
theorem good5 : k5.Valid := Kernel.success_sound (f:=f5) (by native_decide)
end L128.Bound23.Even
#print axioms L128.Bound23.Even.good4
#print axioms L128.Bound23.Even.good5
