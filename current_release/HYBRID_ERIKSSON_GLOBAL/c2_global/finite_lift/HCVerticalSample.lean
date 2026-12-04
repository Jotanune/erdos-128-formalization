import HCVerticalGraph
import HCThinPrice
import HCComplement

namespace HybridFiniteLift.HC.Vertical

set_option exponentiation.threshold 2048

def full : Nat := 2^410-1
theorem every_host : ∀ h : Fin 410, full.testBit h.val=true := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide

theorem word3 : ∀ i : Fin 8, Catalogue.pack 3 (fun j => i.val.testBit j.val) = i.val := by decide
theorem word6 : ∀ i : Fin 38, Catalogue.pack 6 (fun j => i.val.testBit j.val) = i.val := by
  set_option maxRecDepth 200000 in decide

structure Geometry where
  core : Fin 6 → Nat
  root : Fin 6 → Fin 3 → Nat
  left : Fin 6 → Nat
  right : Fin 6 → Nat

def rootAt (d : Geometry) (h : Fin 410) (i : Fin 6) : Positions :=
  ⟨readCode (d.root i) h.val,Catalogue.pack_lt 3 _⟩
def classAt (d : Geometry) (h : Fin 410) : Fin 38 := ⟨(readCode d.core h.val)%38, Nat.mod_lt _ (by decide)⟩
def posLane (d : Geometry) (i : Fin 6) (v : Positions) := project full (d.root i) v.val
def classLane (d : Geometry) (k : Fin 38) := project full d.core k.val

theorem root_at (d : Geometry) (h : Fin 410) (i : Fin 6) (v : Positions) :
    (posLane d i v).testBit h.val = true ↔ v=rootAt d h i := by
  rw [posLane,project_hit full h.val v.val (d.root i) (every_host h) (word3 v)]
  exact ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩

def classesComplete (d : Geometry) : Prop := anyBits (List.ofFn (classLane d)) = full

theorem class_lt (d : Geometry) (h : Fin 410) (all : classesComplete d) : readCode d.core h.val < 38 := by
  have eq := congrArg (fun z : Nat => z.testBit h.val) all
  have host : (anyBits (List.ofFn (classLane d))).testBit h.val=true := eq.trans (every_host h)
  obtain ⟨s,m,k⟩ := (union_hit _ _).mp host
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  have p := (project_hit full h.val i.val d.core (every_host h) (word6 i)).mp k
  rw [p]
  exact i.isLt

theorem class_at (d : Geometry) (h : Fin 410) (valid : classesComplete d) (k : Fin 38) :
    (classLane d k).testBit h.val=true ↔ k = classAt d h := by
  rw [classLane,project_hit full h.val k.val d.core (every_host h) (word6 k)]
  have mod : (classAt d h).val = readCode d.core h.val := Nat.mod_eq_of_lt (class_lt d h valid)
  exact ⟨fun e => Fin.ext (e.symm.trans mod.symm),fun e => mod.symm.trans (congrArg Fin.val e).symm⟩

end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.class_at
