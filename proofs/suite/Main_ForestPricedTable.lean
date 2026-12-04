import Main_ForestPricedGrid
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions

def pricedOrdinaryGrid (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (gs : List Slab):Bool:=
  let box:=materialize (baseBox b)
  decide (0<(box 4).lo ∧ 0<(box 12).lo) &&
    walkSlabs (fun lo g=>decide (0≤lo) && plainSlab g box w o J H fixed lo) (domainTop box) 0 gs

def pricedSmoothGrid (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (gs : List Slab):Bool:=
  let box:=materialize (baseBox b)
  decide (3/8≤b.xl ∧ 0<(box 4).lo ∧ 0<(box 12).lo) &&
    walkSlabs (fun lo g=>decide (0≤lo) && smoothSlab g b w o J H fixed lo) (domainTop box) 0 gs

theorem priced_ordinary_grid : pricedOrdinaryGrid=archivedGrid .cached:=by
  unfold pricedOrdinaryGrid archivedGrid;simp only [plain_slab_eq,materialize_eq]

theorem priced_smooth_grid : pricedSmoothGrid=rawGrid (.centered [0,1,2]):=by
  unfold pricedSmoothGrid rawGrid;simp only [smooth_slab_eq,materialize_eq]

def pricedCheck (kind : RowMethod) (r : JointRecord):Bool:=
  let grid:=match kind with | .plain=>pricedOrdinaryGrid | .smooth=>pricedSmoothGrid
  let b:=r.region
  let d:=r.energy
  ((((decide (regularBox b bandBottom ∧ b.zl≤b.zh ∧ 0<r.cells) && MultipliersCheck r.left) &&
    MultipliersCheck r.right) && panelChecked b d) && (List.finRange r.cells).all (fun k=>d.passes r.cells k.val)) &&
    (grid b r.left .residual d.base.J d.base.bias r.fixed r.residual &&
     grid b r.right .absolute d.base.J d.base.bias r.fixed r.absolute)

theorem priced_check_eq (kind : RowMethod) : pricedCheck kind=kind.check:=by
  funext r;cases kind <;> simp only [pricedCheck,RowMethod.check,eq_sharedTerminal,eq_sharedRawTerminal,
    priced_ordinary_grid,priced_smooth_grid,archivedTerminal,rawTerminal]

def pricedTable (kind : RowMethod) (s : String) (size : ℕ):Bool:=
  match readJoints s with
  | none=>false
  | some rows=>decide (rows.length=size) && rows.all (pricedCheck kind)

theorem priced_table_eq (kind : RowMethod):pricedTable kind=sharedTable kind:=by
  unfold pricedTable sharedTable;simp only [priced_check_eq]
  funext s size;cases readJoints s <;> rfl

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.priced_ordinary_grid
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.priced_smooth_grid
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.priced_check_eq
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.priced_table_eq
