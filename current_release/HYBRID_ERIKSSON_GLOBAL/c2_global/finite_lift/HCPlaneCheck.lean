import HCPlaneInputs

namespace HybridFiniteLift.HC.Vertical

set_option exponentiation.threshold 2048

def decodeGeometry (d : Array Nat) : Geometry :=
  ⟨fun i => d.getD i.val 0, fun i j => d.getD (6+3*i.val+j.val) 0,
    fun i => d.getD (24+i.val) 0, fun i => d.getD (30+i.val) 0⟩

def cacheClass (p : Array Nat) (k : Fin 38) := p.getD k.val 0
def cachePos (p : Array Nat) (i : Fin 6) (v : Positions) := p.getD (38+8*i.val+v.val) 0

def checkCache (d : Geometry) (p : Array Nat) : Prop :=
  (∀ k : Fin 38,classLane d k=cacheClass p k) ∧ (∀ i : Fin 6,∀ v : Positions,posLane d i v=cachePos p i v)

instance (d : Geometry) (p : Array Nat) : Decidable (checkCache d p) := by unfold checkCache; infer_instance

def checkShape (d : Geometry) (p : Array Nat) (a y : Positions) : Prop :=
  anyBits (List.ofFn (cacheClass p))=full ∧
  (∀ i : Fin 6,cachePos p i a=0 ∧ cachePos p i y=0) ∧
  (∀ i j : Fin 6,i≠j → ∀ v : Positions,cachePos p i v &&& cachePos p j v=0) ∧
  (∀ i : Fin 6,choose (cachePos p i) (fun v => original v a)=d.left i) ∧
  (∀ i : Fin 6,choose (cachePos p i) (fun v => original v y)=d.right i) ∧
  (∀ t : Fin 15,choose (cachePos p (lhs t)) (fun v => choose (cachePos p (rhs t)) (original v)) =
    choose (cacheClass p) (fun k => if Catalogue.raw 6 (coreMatrices.getD k.val 0) (lhs t) (rhs t) then full else 0))

instance (d : Geometry) (p : Array Nat) (a y : Positions) : Decidable (checkShape d p a y) := by unfold checkShape; infer_instance

theorem cached_geometry (d : Geometry) (p : Array Nat) (a y : Positions) (C : checkCache d p)
    (S : checkShape d p a y) : GeometryOK d original a y := by
  obtain ⟨c,f⟩ := C
  have cfun : classLane d = cacheClass p := funext c
  have pfun : posLane d = cachePos p := funext (fun i => funext (f i))
  unfold GeometryOK classesComplete
  rw [cfun,pfun]
  exact S

def inputOK (j : Nat) : Prop := ∀ i k : Positions,
  (original i k).testBit j = Catalogue.raw 8 (Catalogue.hosts8.getD j 0) i k

instance (j : Nat) : Decidable (inputOK j) := by unfold inputOK; infer_instance
end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.cached_geometry
