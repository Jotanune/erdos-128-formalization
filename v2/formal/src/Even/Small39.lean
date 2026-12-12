import Even.Binary
namespace L128.Bound23.Even
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def k39 : Kernel := kernelData% "data/even/k39.bin"
def f39 : Factor := factorData% "data/even/f39.bin"
theorem good39 : k39.Valid := Kernel.success_sound (f:=f39) (by native_decide)
def k40 : Kernel := kernelData% "data/even/k40.bin"
def f40 : Factor := factorData% "data/even/f40.bin"
theorem good40 : k40.Valid := Kernel.success_sound (f:=f40) (by native_decide)
def k41 : Kernel := kernelData% "data/even/k41.bin"
def f41 : Factor := factorData% "data/even/f41.bin"
theorem good41 : k41.Valid := Kernel.success_sound (f:=f41) (by native_decide)
def k42 : Kernel := kernelData% "data/even/k42.bin"
def f42 : Factor := factorData% "data/even/f42.bin"
theorem good42 : k42.Valid := Kernel.success_sound (f:=f42) (by native_decide)
def k43 : Kernel := kernelData% "data/even/k43.bin"
def f43 : Factor := factorData% "data/even/f43.bin"
theorem good43 : k43.Valid := Kernel.success_sound (f:=f43) (by native_decide)
def k44 : Kernel := kernelData% "data/even/k44.bin"
def f44 : Factor := factorData% "data/even/f44.bin"
theorem good44 : k44.Valid := Kernel.success_sound (f:=f44) (by native_decide)
def k45 : Kernel := kernelData% "data/even/k45.bin"
def f45 : Factor := factorData% "data/even/f45.bin"
theorem good45 : k45.Valid := Kernel.success_sound (f:=f45) (by native_decide)
def k46 : Kernel := kernelData% "data/even/k46.bin"
def f46 : Factor := factorData% "data/even/f46.bin"
theorem good46 : k46.Valid := Kernel.success_sound (f:=f46) (by native_decide)
def k47 : Kernel := kernelData% "data/even/k47.bin"
def f47 : Factor := factorData% "data/even/f47.bin"
theorem good47 : k47.Valid := Kernel.success_sound (f:=f47) (by native_decide)
end L128.Bound23.Even
#print axioms L128.Bound23.Even.good39
#print axioms L128.Bound23.Even.good40
#print axioms L128.Bound23.Even.good41
#print axioms L128.Bound23.Even.good42
#print axioms L128.Bound23.Even.good43
#print axioms L128.Bound23.Even.good44
#print axioms L128.Bound23.Even.good45
#print axioms L128.Bound23.Even.good46
#print axioms L128.Bound23.Even.good47
