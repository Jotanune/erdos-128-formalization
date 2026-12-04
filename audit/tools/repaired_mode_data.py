"""Round archived perturbation coordinates outward on a fixed dyadic grid."""
from fractions import Fraction
from pathlib import Path
import json
from hashlib import sha256
from census import OUT, SP

def code():
    raw=(SP/"r4_repair_cert.json").read_bytes()
    cert=json.loads(raw)
    units=cert["row"]["units"]
    assert sum(units)==574 and cert["order"][:2]==[16,17]
    scale=2**320
    grid=2**32
    ends=[]
    for z,u in zip(cert["proposal"]["trial"],units,strict=True):
        c=Fraction(z*grid*sum(units),scale*u).__floor__()
        ends.append("⟨"+str((c-1)*(scale//grid))+","+str((c+2)*(scale//grid))+"⟩")
    return """import Main_PolicyLobeMode
import R4_RepairedBarrier
open SpectralReplay R3Spectral
namespace SparseHalfSuite.RepairedPhysical
open SparseHalfSuite.ReplayBounds
def graph := R4Repaired.data.graph
def sites := (List.range 18).toArray
def boxes : Vec := #["""+",\n".join(ends)+"""]
def modeData : Bool := match lobeBoxes graph sites R4Repaired.spectrum with
  | none => false
  | some a => a.size==18 && (List.range 18).all fun i =>
    let w := SpectralReplay.get graph.W i
    let d := (SpectralReplay.get a i).div w
    w.avoidZero && (SpectralReplay.get boxes i).lo≤d.lo && d.hi≤(SpectralReplay.get boxes i).hi
theorem box_count : boxes.size=18 := by rfl
#print axioms SparseHalfSuite.RepairedPhysical.box_count
end SparseHalfSuite.RepairedPhysical
-- Rational coordinate proposal source (SHA-256): """+sha256(raw).hexdigest()+"\n"
if __name__=="__main__":
    import sys
    p=OUT/"lean_suite/Main_RepairedModeData.lean"
    if "--write" in sys.argv:p.write_bytes(code().encode())
    assert p.read_bytes()==code().encode()
