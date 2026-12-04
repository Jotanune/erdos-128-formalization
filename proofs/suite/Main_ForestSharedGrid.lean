import Main_ForestSharedPolynomials
import Main_ForestJointDecode
import Main_ForestCenteredTerminal
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions
variable {n : ℕ}

def sharedChoice (a : Choice) (m : Method (n:=n)) (w : Multipliers) (o : ForestObservable)
    (high : Bool) (x : Input n) (box : Fin n→QInterval) (lo hi : ℚ):Bool:=
  let f:=intercept w o high x
  let s:=slope w o high x
  (a.guard high lo && shareQuadratic m (signPolynomial s a.positive).coeffs box lo hi 0) &&
  match a with
  | .tail=>shareCubic m (higherProduct f (tail x) s x.h) box lo hi 0
  | _=>shareQuadratic m (affineProduct f s (a.endpoint x)).coeffs box lo hi 0

theorem eq_sharedChoice : sharedChoice (n:=n) = choiceCheck (n:=n) := by
  unfold sharedChoice choiceCheck
  simp only [share_quadratic_eq,share_cubic_eq,materialize_eq]

  funext rule;cases rule <;> rfl

def sharedMixed (m : Method (n:=n)) (f : Quadratic n) (s : Linear n) (box : Fin n→QInterval)
    (lo hi l u A B F : ℚ):Bool:=
  ((shareQuadratic m f.coeffs box lo hi F && shareQuadratic m (signPolynomial s true).coeffs box lo hi (-A)) &&
    shareQuadratic m (signPolynomial s false).coeffs box lo hi B) &&
    decide (F+max (max (A*l) (A*u)) (max (B*l) (B*u))≤0)

theorem eq_sharedMixed : sharedMixed (n:=n) = mixedCheck (n:=n) := by
  unfold sharedMixed mixedCheck
  simp only [share_quadratic_eq,share_cubic_eq,materialize_eq,eq_sharedChoice]

def SlabRule.sharedAccept (rule : SlabRule) (m : Method (n:=15)) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed high : Bool) (p : Piece) (box : Fin 15→QInterval) (lo hi : ℚ):Bool:=
  let x:=(observedCut fixed).input w o J H p.hinge.1 p.hinge.2
  let tape:=slabBox box lo hi
  let l:=leftPrice high lo (box 4).hi
  let u:=rightPrice high lo (box 4).lo (alphaHi box)
  match rule with
  | .endpoint a=>sharedChoice a m w o high x tape lo hi
  | .mixed A B F=>sharedMixed m (intercept w o high x) (slope w o high x) tape lo hi l u A B F
  | .vacant=>decide (u<l)

theorem eq_SlabRule_sharedAccept : SlabRule.sharedAccept  = SlabRule.accept  := by
  unfold SlabRule.sharedAccept SlabRule.accept
  simp only [share_quadratic_eq,share_cubic_eq,materialize_eq,eq_sharedChoice,eq_sharedMixed]

  funext rule;cases rule <;> rfl

def Slab.sharedCheck (g : Slab) (m : Method (n:=15)) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (box : Fin 15→QInterval) (lo : ℚ): Bool:=
  (((decide (lo≤g.endAt) && g.piece.eligible (box 3) lo g.endAt) &&
    g.lowRule.sharedAccept m w o J H fixed false g.piece box lo g.endAt) &&
    g.highRule.sharedAccept m w o J H fixed true g.piece box lo g.endAt)

theorem eq_Slab_sharedCheck : Slab.sharedCheck  = Slab.check  := by
  unfold Slab.sharedCheck Slab.check
  simp only [share_quadratic_eq,share_cubic_eq,materialize_eq,eq_sharedChoice,eq_sharedMixed,eq_SlabRule_sharedAccept]

def sharedGrid (m : Method (n:=15)) (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (gs : List Slab):Bool:=
  let box:=materialize (baseBox b)
  decide (0<(box 4).lo ∧ 0<(box 12).lo) &&
    walkSlabs (fun lo g=>decide (0≤lo) && g.sharedCheck m w o J H fixed box lo) (domainTop box) 0 gs

theorem eq_sharedGrid : sharedGrid  = archivedGrid  := by
  unfold sharedGrid archivedGrid
  simp only [share_quadratic_eq,share_cubic_eq,materialize_eq,eq_sharedChoice,eq_sharedMixed,eq_SlabRule_sharedAccept,eq_Slab_sharedCheck]

def sharedTerminal (m : Method (n:=15)) (b : OuterRecord) (d : PanelParameters)
    (left right : Multipliers) (fixed : Bool) (residual absolute : List Slab) (n : ℕ):Bool:=
  ((((decide (regularBox b bandBottom ∧ b.zl≤b.zh ∧ 0<n) && MultipliersCheck left) &&
    MultipliersCheck right) && panelChecked b d) && (List.finRange n).all (fun k=>d.passes n k.val)) &&
    (sharedGrid m b left .residual d.base.J d.base.bias fixed residual &&
     sharedGrid m b right .absolute d.base.J d.base.bias fixed absolute)

theorem eq_sharedTerminal : sharedTerminal  = archivedTerminal  := by
  unfold sharedTerminal archivedTerminal
  simp only [share_quadratic_eq,share_cubic_eq,materialize_eq,eq_sharedChoice,eq_sharedMixed,eq_SlabRule_sharedAccept,eq_Slab_sharedCheck,eq_sharedGrid]

def sharedRawRule (rule : SlabRule) (m : Method (n:=6)) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (b : OuterRecord) (fixed high : Bool) (p : Piece) (lo hi : ℚ):Bool:=
  let obs:=rawObs (currentCap b fixed)
  let hinge:=rawHinge p obs.q
  let input:=obs.input w o J H hinge.1 hinge.2
  let tape:=rawBounds b lo hi
  let l:=leftPrice high lo (baseBox b 4).hi
  let u:=rightPrice high lo (baseBox b 4).lo (alphaHi (baseBox b))
  match rule with
  | .vacant=>decide (u<l)
  | .endpoint a=>sharedChoice a m w o high input tape lo hi
  | .mixed A B F=>sharedMixed m (intercept w o high input) (slope w o high input) tape lo hi l u A B F

theorem eq_sharedRawRule : sharedRawRule  = rawRule  := by
  unfold sharedRawRule rawRule
  simp only [share_quadratic_eq,share_cubic_eq,materialize_eq,eq_sharedChoice,eq_sharedMixed,eq_SlabRule_sharedAccept,eq_Slab_sharedCheck,eq_sharedGrid,eq_sharedTerminal]

  funext rule;cases rule <;> rfl

def sharedRawSlab (g : Slab) (m : Method (n:=6)) (b : OuterRecord) (w : Multipliers)
    (o : ForestObservable) (J H : ℚ) (fixed : Bool) (lo : ℚ): Bool:=
  (((decide (lo≤g.endAt) && g.piece.eligible (baseBox b 3) lo g.endAt) &&
    sharedRawRule g.lowRule m w o J H b fixed false g.piece lo g.endAt) &&
    sharedRawRule g.highRule m w o J H b fixed true g.piece lo g.endAt)

theorem eq_sharedRawSlab : sharedRawSlab  = rawSlabCheck  := by
  unfold sharedRawSlab rawSlabCheck
  simp only [share_quadratic_eq,share_cubic_eq,materialize_eq,eq_sharedChoice,eq_sharedMixed,eq_SlabRule_sharedAccept,eq_Slab_sharedCheck,eq_sharedGrid,eq_sharedTerminal,eq_sharedRawRule]

def sharedRawGrid (m : Method (n:=6)) (b : OuterRecord) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (fixed : Bool) (gs : List Slab):Bool:=
  let box:=materialize (baseBox b)
  decide (3/8≤b.xl ∧ 0<(box 4).lo ∧ 0<(box 12).lo) &&
    walkSlabs (fun lo g=>decide (0≤lo) && sharedRawSlab g m b w o J H fixed lo) (domainTop box) 0 gs

theorem eq_sharedRawGrid : sharedRawGrid  = rawGrid  := by
  unfold sharedRawGrid rawGrid
  simp only [share_quadratic_eq,share_cubic_eq,materialize_eq,eq_sharedChoice,eq_sharedMixed,eq_SlabRule_sharedAccept,eq_Slab_sharedCheck,eq_sharedGrid,eq_sharedTerminal,eq_sharedRawRule,eq_sharedRawSlab]

def sharedRawTerminal (m : Method (n:=6)) (b : OuterRecord) (d : PanelParameters)
    (left right : Multipliers) (fixed : Bool) (residual absolute : List Slab) (n : ℕ):Bool:=
  ((((decide (regularBox b bandBottom ∧ b.zl≤b.zh ∧ 0<n) && MultipliersCheck left) &&
    MultipliersCheck right) && panelChecked b d) && (List.finRange n).all (fun k=>d.passes n k.val)) &&
    (sharedRawGrid m b left .residual d.base.J d.base.bias fixed residual &&
     sharedRawGrid m b right .absolute d.base.J d.base.bias fixed absolute)

theorem eq_sharedRawTerminal : sharedRawTerminal  = rawTerminal  := by
  unfold sharedRawTerminal rawTerminal
  simp only [share_quadratic_eq,share_cubic_eq,materialize_eq,eq_sharedChoice,eq_sharedMixed,eq_SlabRule_sharedAccept,eq_Slab_sharedCheck,eq_sharedGrid,eq_sharedTerminal,eq_sharedRawRule,eq_sharedRawSlab,eq_sharedRawGrid]

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eq_sharedChoice
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eq_sharedMixed
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eq_SlabRule_sharedAccept
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eq_Slab_sharedCheck
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eq_sharedGrid
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eq_sharedTerminal
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eq_sharedRawRule
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eq_sharedRawSlab
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eq_sharedRawGrid
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.eq_sharedRawTerminal
