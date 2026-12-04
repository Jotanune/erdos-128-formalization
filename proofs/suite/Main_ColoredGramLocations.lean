import Main_ColoredGramProgram
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

abbrev CellCode:=Stage×Nat×Nat×Nat
def GramSlot.code (s:GramSlot) (i j:Nat):CellCode:=(s.stage,s.block,i,j)
def GramSlot.coord (s:GramSlot) (i j:Nat):Nat:=s.offset+packed s.width i j

def decodedLocations:Array (Option CellCode):=rawSlots.foldl (fun vec s=>
  (upperCoordinates s.width).foldl (fun arr p=>arr.set! (s.coord p.1 p.2) (some (s.code p.1 p.2))) vec)
    (Array.replicate gramAtlas.factors.size none)

def GramSlot.valid (s:GramSlot):Bool:=
  0<s.width && s.stage.shape.widths[s.block]?==some s.width && s.stage.shape.offsets[s.block]?==some s.offset &&
  bounded s.width (fun i=>bounded s.width (fun j=>if i≤j then
    let pos:=s.coord i j
    pos<gramAtlas.factors.size && (decodedLocations[pos]?.join)==some (s.code i j) &&
      atW gramAtlas.factors pos*s.stage.divisor==720 else true))

theorem gram_locations : rawSlots.all GramSlot.valid=true := by native_decide

theorem GramSlot.recovers (s:GramSlot) (used:s∈rawSlots) {i j:Nat} (hi:i<s.width) (hj:j<s.width) (hij:i≤j):
    s.stage.shape.widths[s.block]?=some s.width ∧ s.stage.shape.offsets[s.block]?=some s.offset ∧
    s.coord i j<gramAtlas.factors.size ∧ (decodedLocations[s.coord i j]?.join)=some (s.code i j) ∧
    atW gramAtlas.factors (s.coord i j)*s.stage.divisor=720:=by
  have good:=List.all_eq_true.mp gram_locations s used
  simp only [GramSlot.valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
  have item:=(bounded_iff _ _).mp ((bounded_iff _ _).mp good.2 i hi) j hj
  simp only [hij,if_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at item
  exact ⟨good.1.1.2,good.1.2,item.1.1,item.1.2,item.2⟩

theorem cell_unique (s t:GramSlot) (hs:s∈rawSlots) (ht:t∈rawSlots) {i j a b:Nat}
    (hi:i<s.width) (hj:j<s.width) (le:i≤j) (ha:a<t.width) (hb:b<t.width) (ord:a≤b)
    (coord:s.coord i j=t.coord a b):s.code i j=t.code a b:=by
  have one:=(s.recovers hs hi hj le).2.2.2.1
  have two:=(t.recovers ht ha hb ord).2.2.2.1
  rw [coord,two] at one
  exact (Option.some.inj one).symm
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.gram_locations
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramSlot.recovers
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.cell_unique
