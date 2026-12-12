import HostData.Plain2

namespace L128.Host.Plain
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def book3 : Book := ⟨3,0x30404000000000000020400000000000000000000⟩
def hints3 : List Nat := [
  0x21000008802000040800040801000008800021001000044000044000,
  0x47ff000044000044002000028000028002000044000044001]

theorem step3 : check false 2 book2 book3 hints3 = true := by decide +kernel
theorem cover3 : Covers false 3 book3 := advance cover2 step3

end L128.Host.Plain
#print axioms L128.Host.Plain.step3
#print axioms L128.Host.Plain.cover3
