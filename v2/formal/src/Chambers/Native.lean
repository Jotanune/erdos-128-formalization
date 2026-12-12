import Chambers.Restriction
import Price.Direct.PaidD
import Ramp.Binder.PaidD
import Bound23.SumAll

namespace L128.Bound23.Price.Restrict
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def sources := LedgerD.entries.filter (useRule 1002) ++
  LedgerD.entries.filter (Ramp.belongs UpperA.slab)
def belongs (s : Slab) (x : Lanes.Term) : Bool :=
  x.group == 4 && s.support.key == "Central" &&
  decide (x.ident < 21 ∨ x.ident = 22 ∨ x.ident = 23)
def terms := LedgerC.entries.filter (belongs Central.slab)
def references : List (ℕ × ℕ) := [(1101, 13169), (1103, 13169), (1110, 13169), (1116, 13169), (1127, 13169), (1128, 13169), (1129, 13169), (1130, 13169), (1133, 13169), (1147, 13169), (1148, 13169), (1150, 13169), (1154, 13169), (1155, 13169), (1159, 13169), (1223, 13169), (1224, 13169), (1062, 13169), (1064, 26338), (1065, 26338), (1083, 26338), (973, 26338), (986, 13169)]

theorem bridge : route sources terms references = true := by decide +kernel

theorem upper (bcl : Selection.Partitions.{u}) : Paid.{u} UpperA.slab sources := by
  intro V _ G w tf hw ce hr x hx
  rcases List.mem_append.mp hx with h|h
  · exact Direct.portionD tf hw ce hr x h
  · exact Ramp.Data.portionD bcl tf hw ce hr x h

theorem central (bcl : Selection.Partitions.{u}) : Paid.{u} Central.slab terms :=
  restriction (upper bcl) bridge

theorem empty {s : Slab} {xs : List Lanes.Term} (h : xs = []) : Paid.{u} s xs := by
  rw [h]
  intro V _ G w tf hw ce hr x hx
  contradiction

theorem prices (bcl : Selection.Partitions.{u}) {p : Program} (hp : p ∈ programs) :
    Paid.{u} p.slab (p.rows.filter (belongs p.slab)) := by
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact empty (List.length_eq_zero_iff.mp (by decide +kernel))
  · exact empty (List.length_eq_zero_iff.mp (by decide +kernel))
  · exact central bcl
  · exact empty (List.length_eq_zero_iff.mp (by decide +kernel))
  · exact empty (List.length_eq_zero_iff.mp (by decide +kernel))
  · exact empty (List.length_eq_zero_iff.mp (by decide +kernel))

theorem lengths : programs.map (fun p => (p.rows.filter (belongs p.slab)).length) =
    [0,0,23,0,0,0] := by decide +kernel

end L128.Bound23.Price.Restrict
#print axioms L128.Bound23.Price.Restrict.bridge
#print axioms L128.Bound23.Price.Restrict.prices
#print axioms L128.Bound23.Price.Restrict.lengths
