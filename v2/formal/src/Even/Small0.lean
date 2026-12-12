import Even.Binary
namespace L128.Bound23.Even
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def k0 : Kernel := kernelData% "data/even/k0.bin"
def f0 : Factor := factorData% "data/even/f0.bin"
theorem good0 : k0.Valid := Kernel.success_sound (f:=f0) (by native_decide)
def k1 : Kernel := kernelData% "data/even/k1.bin"
def f1 : Factor := factorData% "data/even/f1.bin"
theorem good1 : k1.Valid := Kernel.success_sound (f:=f1) (by native_decide)
def k2 : Kernel := kernelData% "data/even/k2.bin"
def f2 : Factor := factorData% "data/even/f2.bin"
theorem good2 : k2.Valid := Kernel.success_sound (f:=f2) (by native_decide)
end L128.Bound23.Even
#print axioms L128.Bound23.Even.good0
#print axioms L128.Bound23.Even.good1
#print axioms L128.Bound23.Even.good2
