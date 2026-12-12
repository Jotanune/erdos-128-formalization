import Fork.Reader
import Price.Plates
import Bound23.SumAll

namespace L128.Bound23.Price.Fork
open Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def belongs (s : Slab) (x : Lanes.Term) : Bool :=
  x.group==4 && (
    if s.support.key="Lower" then decide (2842 ≤ x.ident ∧ x.ident<3232)
    else if s.support.key="UpperA" ∨ s.support.key="UpperB" then
      decide (1187 ≤ x.ident ∧ x.ident<1199)
    else if s.support.key="Central" then x.ident==21
    else false)

def lowerRows := LedgerA.entries.filter (belongs Lower.slab)
def midRows := LedgerC.entries.filter (belongs Central.slab)
def upRows := LedgerD.entries.filter (belongs UpperA.slab)
def highRows := LedgerE.entries.filter (belongs UpperB.slab)

theorem lengths : programs.map (fun p => (p.rows.filter (belongs p.slab)).length) =
    [390,0,1,12,12,0] := by decide +kernel

end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.lengths
