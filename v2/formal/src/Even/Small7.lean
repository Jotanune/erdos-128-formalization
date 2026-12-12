import Even.Binary
namespace L128.Bound23.Even
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def k7 : Kernel := kernelData% "data/even/k7.bin"
def f7 : Factor := factorData% "data/even/f7.bin"
theorem good7 : k7.Valid := Kernel.success_sound (f:=f7) (by native_decide)
def k8 : Kernel := kernelData% "data/even/k8.bin"
def f8 : Factor := factorData% "data/even/f8.bin"
theorem good8 : k8.Valid := Kernel.success_sound (f:=f8) (by native_decide)
end L128.Bound23.Even
#print axioms L128.Bound23.Even.good7
#print axioms L128.Bound23.Even.good8
