import Price.Direct
import Operator.Uses
import Ramp.Location
import Marginal.Main
import Marginal.Leaves
import Cubic.Link
import Chambers.Native
import Chambers.Portfolio
import Fork.Frames
import Projection.Range

/- An exhaustive check on the actual records, not on the lengths of
   external lists. The row with any index not seen by these ten
   mechanisms is rejected. -/
namespace L128.Bound23.Price
open Erdos128 Lanes Universal Cover
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def mapped (s : Slab) (x : Lanes.Term) : Bool :=
  decide (x.group < 4) || (Direct.belongs s x || (Operator.belongs s x ||
    (Ramp.belongs s x || (Trio.belongs s x || (Left.belongs s x ||
    (Cubic.belongs s x || (Chambers.belongs s x || (Restrict.belongs s x ||
    (Fork.belongs s x || Projection.belongs s x)))))))))

theorem exhaustive : programs.all (fun p=>p.rows.all (mapped p.slab)) = true := by
  decide +kernel

theorem dispatch {p : Program} (hp : p ∈ programs)
    (a : Paid.{u} p.slab (p.rows.filter (Direct.belongs p.slab)))
    (b : Paid.{u} p.slab (p.rows.filter (Operator.belongs p.slab)))
    (c : Paid.{u} p.slab (p.rows.filter (Ramp.belongs p.slab)))
    (d : Paid.{u} p.slab (p.rows.filter (Trio.belongs p.slab)))
    (e : Paid.{u} p.slab (p.rows.filter (Left.belongs p.slab)))
    (f : Paid.{u} p.slab (p.rows.filter (Cubic.belongs p.slab)))
    (g : Paid.{u} p.slab (p.rows.filter (Chambers.belongs p.slab)))
    (h : Paid.{u} p.slab (p.rows.filter (Restrict.belongs p.slab)))
    (i : Paid.{u} p.slab (p.rows.filter (Fork.belongs p.slab)))
    (j : Paid.{u} p.slab (p.rows.filter (Projection.belongs p.slab))) :
    Paid.{u} p.slab (p.rows.filter (fun x=>decide (4≤x.group))) := by
  intro V _ G w tf hw ce hr x hx
  obtain ⟨hm,hk⟩ := List.mem_filter.mp hx
  have he := List.all_eq_true.mp (List.all_eq_true.mp exhaustive p hp) x hm
  simp only [mapped,Bool.or_eq_true,decide_eq_true_eq] at he
  rcases he with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht
  · exact (not_lt.mpr (of_decide_eq_true hk) ht).elim
  · exact a tf hw ce hr x (List.mem_filter.mpr ⟨hm,ht⟩)
  · exact b tf hw ce hr x (List.mem_filter.mpr ⟨hm,ht⟩)
  · exact c tf hw ce hr x (List.mem_filter.mpr ⟨hm,ht⟩)
  · exact d tf hw ce hr x (List.mem_filter.mpr ⟨hm,ht⟩)
  · exact e tf hw ce hr x (List.mem_filter.mpr ⟨hm,ht⟩)
  · exact f tf hw ce hr x (List.mem_filter.mpr ⟨hm,ht⟩)
  · exact g tf hw ce hr x (List.mem_filter.mpr ⟨hm,ht⟩)
  · exact h tf hw ce hr x (List.mem_filter.mpr ⟨hm,ht⟩)
  · exact i tf hw ce hr x (List.mem_filter.mpr ⟨hm,ht⟩)
  · exact j tf hw ce hr x (List.mem_filter.mpr ⟨hm,ht⟩)

end L128.Bound23.Price
#print axioms L128.Bound23.Price.exhaustive
#print axioms L128.Bound23.Price.dispatch
