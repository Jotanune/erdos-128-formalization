import Even.Binary
namespace L128.Bound23.Even
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def k19 : Kernel := kernelData% "data/even/k19.bin"
def f19 : Factor := factorData% "data/even/f19.bin"
theorem good19 : k19.Valid := Kernel.success_sound (f:=f19) (by native_decide)
def k20 : Kernel := kernelData% "data/even/k20.bin"
def f20 : Factor := factorData% "data/even/f20.bin"
theorem good20 : k20.Valid := Kernel.success_sound (f:=f20) (by native_decide)
def k21 : Kernel := kernelData% "data/even/k21.bin"
def f21 : Factor := factorData% "data/even/f21.bin"
theorem good21 : k21.Valid := Kernel.success_sound (f:=f21) (by native_decide)
def k22 : Kernel := kernelData% "data/even/k22.bin"
def f22 : Factor := factorData% "data/even/f22.bin"
theorem good22 : k22.Valid := Kernel.success_sound (f:=f22) (by native_decide)
def k23 : Kernel := kernelData% "data/even/k23.bin"
def f23 : Factor := factorData% "data/even/f23.bin"
theorem good23 : k23.Valid := Kernel.success_sound (f:=f23) (by native_decide)
def k24 : Kernel := kernelData% "data/even/k24.bin"
def f24 : Factor := factorData% "data/even/f24.bin"
theorem good24 : k24.Valid := Kernel.success_sound (f:=f24) (by native_decide)
def k25 : Kernel := kernelData% "data/even/k25.bin"
def f25 : Factor := factorData% "data/even/f25.bin"
theorem good25 : k25.Valid := Kernel.success_sound (f:=f25) (by native_decide)
def k26 : Kernel := kernelData% "data/even/k26.bin"
def f26 : Factor := factorData% "data/even/f26.bin"
theorem good26 : k26.Valid := Kernel.success_sound (f:=f26) (by native_decide)
def k27 : Kernel := kernelData% "data/even/k27.bin"
def f27 : Factor := factorData% "data/even/f27.bin"
theorem good27 : k27.Valid := Kernel.success_sound (f:=f27) (by native_decide)
def k28 : Kernel := kernelData% "data/even/k28.bin"
def f28 : Factor := factorData% "data/even/f28.bin"
theorem good28 : k28.Valid := Kernel.success_sound (f:=f28) (by native_decide)
end L128.Bound23.Even
#print axioms L128.Bound23.Even.good19
#print axioms L128.Bound23.Even.good20
#print axioms L128.Bound23.Even.good21
#print axioms L128.Bound23.Even.good22
#print axioms L128.Bound23.Even.good23
#print axioms L128.Bound23.Even.good24
#print axioms L128.Bound23.Even.good25
#print axioms L128.Bound23.Even.good26
#print axioms L128.Bound23.Even.good27
#print axioms L128.Bound23.Even.good28
