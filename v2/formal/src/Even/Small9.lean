import Even.Binary
namespace L128.Bound23.Even
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def k9 : Kernel := kernelData% "data/even/k9.bin"
def f9 : Factor := factorData% "data/even/f9.bin"
theorem good9 : k9.Valid := Kernel.success_sound (f:=f9) (by native_decide)
def k10 : Kernel := kernelData% "data/even/k10.bin"
def f10 : Factor := factorData% "data/even/f10.bin"
theorem good10 : k10.Valid := Kernel.success_sound (f:=f10) (by native_decide)
def k11 : Kernel := kernelData% "data/even/k11.bin"
def f11 : Factor := factorData% "data/even/f11.bin"
theorem good11 : k11.Valid := Kernel.success_sound (f:=f11) (by native_decide)
def k12 : Kernel := kernelData% "data/even/k12.bin"
def f12 : Factor := factorData% "data/even/f12.bin"
theorem good12 : k12.Valid := Kernel.success_sound (f:=f12) (by native_decide)
def k13 : Kernel := kernelData% "data/even/k13.bin"
def f13 : Factor := factorData% "data/even/f13.bin"
theorem good13 : k13.Valid := Kernel.success_sound (f:=f13) (by native_decide)
def k14 : Kernel := kernelData% "data/even/k14.bin"
def f14 : Factor := factorData% "data/even/f14.bin"
theorem good14 : k14.Valid := Kernel.success_sound (f:=f14) (by native_decide)
def k15 : Kernel := kernelData% "data/even/k15.bin"
def f15 : Factor := factorData% "data/even/f15.bin"
theorem good15 : k15.Valid := Kernel.success_sound (f:=f15) (by native_decide)
def k16 : Kernel := kernelData% "data/even/k16.bin"
def f16 : Factor := factorData% "data/even/f16.bin"
theorem good16 : k16.Valid := Kernel.success_sound (f:=f16) (by native_decide)
def k17 : Kernel := kernelData% "data/even/k17.bin"
def f17 : Factor := factorData% "data/even/f17.bin"
theorem good17 : k17.Valid := Kernel.success_sound (f:=f17) (by native_decide)
def k18 : Kernel := kernelData% "data/even/k18.bin"
def f18 : Factor := factorData% "data/even/f18.bin"
theorem good18 : k18.Valid := Kernel.success_sound (f:=f18) (by native_decide)
end L128.Bound23.Even
#print axioms L128.Bound23.Even.good9
#print axioms L128.Bound23.Even.good10
#print axioms L128.Bound23.Even.good11
#print axioms L128.Bound23.Even.good12
#print axioms L128.Bound23.Even.good13
#print axioms L128.Bound23.Even.good14
#print axioms L128.Bound23.Even.good15
#print axioms L128.Bound23.Even.good16
#print axioms L128.Bound23.Even.good17
#print axioms L128.Bound23.Even.good18
