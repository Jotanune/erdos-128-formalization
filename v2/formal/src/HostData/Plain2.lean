import HostData.Plain1

namespace L128.Host.Plain
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def book2 : Book := ⟨2,0x102000000000000000000⟩
def hints2 : List Nat := [
  0x4000004001000004000004000]

theorem step2 : check false 1 book1 book2 hints2 = true := by decide +kernel
theorem cover2 : Covers false 2 book2 := advance cover1 step2

end L128.Host.Plain
#print axioms L128.Host.Plain.step2
#print axioms L128.Host.Plain.cover2
