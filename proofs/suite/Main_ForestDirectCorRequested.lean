import Main_ForestFrozenTable
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions

structure DeferredSide (n : ℕ) where
  positive : Thunk (FrozenFour n)
  negative : Thunk (FrozenFour n)
  bare : Thunk (FrozenFour n)
  one : Thunk (FrozenFour n)
  capacity : Thunk (FrozenFour n)
  half : Thunk (FrozenFour n)
  flip : Thunk (FrozenFour n)
  tail : Thunk (FrozenFour n)

def deferSide {n : ℕ} {b : Fin n→QInterval} {axes : List (Fin n)} (x : PackedInput (jetModel b axes))
    (w : Multipliers) (o : ForestObservable) (high : Bool) : DeferredSide n :=
  let f := packedIntercept w o high x
  let s := packedSlope w o high x
  let endCost (a : Choice) := frozenQuad (packedAffine f s (a.packedEndpoint x))
  ⟨Thunk.mk (fun _=>frozenQuad (packedSign s true)),Thunk.mk (fun _=>frozenQuad (packedSign s false)),
   Thunk.mk (fun _=>frozenQuad f),Thunk.mk (fun _=>endCost .one),Thunk.mk (fun _=>endCost .capacity),
   Thunk.mk (fun _=>endCost .lowerHalf),Thunk.mk (fun _=>endCost .flip),
   Thunk.mk (fun _=>frozenCube (packedHigher f (packedTail x) s x.h))⟩

def DeferredSide.endpoint {n : ℕ} (s : DeferredSide n) (a : Choice) :=
  match a with
  | .one=>s.one.get | .capacity=>s.capacity.get | .lowerHalf | .upperHalf=>s.half.get | .flip=>s.flip.get | .tail=>s.tail.get

def DeferredSide.accept {n : ℕ} (s : DeferredSide n) (b : Fin n→QInterval) (axes : List (Fin n))
    (high : Bool) (rule : SlabRule) (l u lo hi : ℚ) : Bool :=
  let q f := FrozenCheck f b axes false lo hi
  match rule with
  | .vacant=>decide (u<l)
  | .endpoint a=>
    (a.guard high lo && q (if a.positive then s.positive.get else s.negative.get) 0) &&
    FrozenCheck (s.endpoint a) b axes (match a with | .tail=>true | _=>false) lo hi 0
  | .mixed A B F=>((q s.bare.get F && q s.positive.get (-A)) && q s.negative.get B) &&
      decide (F+max (max (A*l) (A*u)) (max (B*l) (B*u))≤0)

theorem defer_side_agrees {n : ℕ} {box : Fin n→QInterval} {axes : List (Fin n)}
    (x : PackedInput (jetModel box axes)) (w : Multipliers) (o : ForestObservable)
    (high : Bool) (rule : SlabRule) (l u lo hi : ℚ) :
    (deferSide x w o high).accept box axes high rule l u lo hi =
      (freezeSide x w o high).accept box axes high rule l u lo hi := by
  cases rule with
  | vacant=>rfl
  | mixed _ _ _=>rfl
  | endpoint a=>cases a <;> rfl

structure DeferredPiece where
  box : Fin 6→QInterval
  low : DeferredSide 6
  high : DeferredSide 6

def deferPiece (p : Piece) (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (lo hi : ℚ) : DeferredPiece :=
  let box:=materialize (rawBounds b lo hi)
  let obs:=packedRaw (d:=jetModel box [0,1,2]) (currentCap b fixed)
  let z:=smoothHinge p obs.q
  let x:=obs.input w o J H z.1 z.2
  ⟨box,deferSide x w o false,deferSide x w o true⟩

def DeferredPiece.testSide (p : DeferredPiece) (high : Bool) (r : SlabRule) (l u lo hi : ℚ) :=
  (if high then p.high else p.low).accept p.box [0,1,2] high r l u lo hi

theorem defer_piece_agrees (p : Piece) (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed high : Bool) (a c : ℚ) (rule : SlabRule) (l u lo hi : ℚ) :
    (deferPiece p b w o J H fixed a c).testSide high rule l u lo hi =
    (freezePiece p b w o J H fixed a c).testSide high rule l u lo hi := by
  cases high <;> exact defer_side_agrees _ _ _ _ _ _ _ _ _

def deferredCell (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (storedLow storedHigh : DeferredPiece)
    (lo : ℚ) (g : Slab) : Bool :=
  let box:=baseBox b
  let range:=outerDegreeEnd g.piece lo g.endAt (domainTop box)
  let piece:=match g.piece with
    | .low=>storedLow | .high=>storedHigh
    | .crossing=>deferPiece .crossing b w o J H fixed lo g.endAt
  let check side r:=piece.testSide side r (leftPrice side lo (box 4).hi)
    (rightPrice side lo (box 4).lo (alphaHi box)) lo g.endAt
  decide (0≤lo ∧ range.1≤lo ∧ lo≤g.endAt ∧ g.endAt≤range.2) &&
    g.piece.eligible (box 3) lo g.endAt && check false g.lowRule && check true g.highRule


theorem deferred_cell_agrees (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (lo : ℚ) (g : Slab) :
    deferredCell b w o J H fixed (deferPiece .low b w o J H fixed 0 (domainTop (baseBox b)))
      (deferPiece .high b w o J H fixed 0 (domainTop (baseBox b))) lo g =
    frozenCell b w o J H fixed (freezePiece .low b w o J H fixed 0 (domainTop (baseBox b)))
      (freezePiece .high b w o J H fixed 0 (domainTop (baseBox b))) lo g := by
  rcases g with ⟨hi,p,a,c⟩
  cases p <;> simp only [deferredCell,frozenCell,defer_piece_agrees]

def deferredGrid (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (gs : List Slab) : Bool :=
  let box:=baseBox b
  let top:=domainTop box
  let low:=deferPiece .low b w o J H fixed 0 top
  let high:=deferPiece .high b w o J H fixed 0 top
  decide (3/8≤b.xl ∧ 0<(box 4).lo ∧ 0<(box 12).lo) &&
    walkSlabs (deferredCell b w o J H fixed low high) top 0 gs


theorem deferred_grid_agrees : deferredGrid=frozenGrid := by
  funext b w o J H fixed gs
  unfold deferredGrid frozenGrid
  dsimp only
  rw [show (deferredCell b w o J H fixed (deferPiece .low b w o J H fixed 0 (domainTop (baseBox b)))
    (deferPiece .high b w o J H fixed 0 (domainTop (baseBox b)))) =
    frozenCell b w o J H fixed (freezePiece .low b w o J H fixed 0 (domainTop (baseBox b)))
    (freezePiece .high b w o J H fixed 0 (domainTop (baseBox b))) from by
      funext lo g;exact deferred_cell_agrees b w o J H fixed lo g]

def deferredRow (strong : Bool) (r : JointRecord) : Bool :=
  (if strong then Correlated.energyDomain r else legacyEnergy r) &&
    deferredGrid r.region r.left .residual r.energy.base.J r.energy.base.bias r.fixed r.residual &&
    deferredGrid r.region r.right .absolute r.energy.base.J r.energy.base.bias r.fixed r.absolute

def deferredTable (strong : Bool) (s : String) (n : ℕ) : Bool :=
  match readJoints s with
  | none=>false
  | some rows=>decide (rows.length=n) && rows.all (deferredRow strong)

theorem deferred_table_agrees (strong : Bool) : deferredTable strong=frozenTable strong:=by
  have row : deferredRow strong=frozenRow strong:=by funext r;simp only [deferredRow,frozenRow,deferred_grid_agrees]
  funext s n;unfold deferredTable frozenTable;rw [row];cases readJoints s <;> rfl

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.defer_side_agrees
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.defer_piece_agrees
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.deferred_cell_agrees
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.deferred_grid_agrees
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.deferred_table_agrees
