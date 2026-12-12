import HostData.Plain0

namespace L128.Host.Plain
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def book1 : Book := ⟨1,0x0⟩
def hints1 : List Nat := [
  0x0]

theorem step1 : check false 0 book0 book1 hints1 = true := by decide +kernel
theorem cover1 : Covers false 1 book1 := advance cover0 step1

end L128.Host.Plain
#print axioms L128.Host.Plain.step1
#print axioms L128.Host.Plain.cover1
