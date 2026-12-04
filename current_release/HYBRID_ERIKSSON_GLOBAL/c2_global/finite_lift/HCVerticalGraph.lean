import HCVerticalCounter
import HCBitLogic

namespace HybridFiniteLift.HC.Vertical

def allOn (full : Nat) : List Nat → Nat
 | [] => full
 | x::xs => x &&& allOn full xs

theorem union_hit (xs : List Nat) (h : Nat) :
    (anyBits xs).testBit h = true ↔ ∃ x ∈ xs, x.testBit h = true := by
  induction xs with
  | nil => simp [anyBits]
  | cons a xs ih => simp [anyBits,Nat.testBit_or,ih]

theorem intersect_hit (xs : List Nat) (full h : Nat) (good : full.testBit h = true) :
    (allOn full xs).testBit h = true ↔ ∀ x ∈ xs,x.testBit h = true := by
  induction xs with
  | nil => simp [allOn,good]
  | cons a xs ih => simp [allOn,Nat.testBit_and,ih]

def project {n : Nat} (full : Nat) (ps : Fin n → Nat) (val : Nat) : Nat :=
  allOn full (List.ofFn (fun j => if val.testBit j.val then ps j else full ^^^ ps j))

def readCode {n : Nat} (ps : Fin n → Nat) (h : Nat) := Catalogue.pack n (fun j => (ps j).testBit h)

theorem project_hit {n : Nat} (full h val : Nat) (ps : Fin n → Nat) (good : full.testBit h = true)
    (canon : Catalogue.pack n (fun j => val.testBit j.val) = val) :
    (project full ps val).testBit h = true ↔ readCode ps h = val := by
  rw [project,intersect_hit _ _ _ good]
  have point (j : Fin n) : ((if val.testBit j.val then ps j else full ^^^ ps j)).testBit h=true ↔
      (ps j).testBit h=val.testBit j.val := by
    cases hv : val.testBit j.val <;> cases hb : (ps j).testBit h <;> simp [hv,hb,good,Nat.testBit_xor]
  constructor
  · intro H
    exact (congrArg (Catalogue.pack n) (funext fun j => (point j).mp (H _ (List.mem_ofFn.mpr ⟨j,rfl⟩)))).trans canon
  · intro H _ mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    apply (point j).mpr
    change Catalogue.pack n (fun t => (ps t).testBit h) = val at H
    have e := congrArg (fun z : Nat => z.testBit j.val) H
    simpa only [Catalogue.pack_bit] using e

def choose {n : Nat} (cells test : Fin n → Nat) := anyBits (List.ofFn (fun i => cells i &&& test i))

theorem choose_hit {n : Nat} (cells test : Fin n → Nat) (h : Nat) (v : Fin n)
    (decodes : ∀ i, (cells i).testBit h=true ↔ i=v) :
    (choose cells test).testBit h=true ↔ (test v).testBit h=true := by
  rw [choose,union_hit]
  constructor
  · rintro ⟨z,hz,hz'⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    obtain ⟨a,b⟩ : (cells i).testBit h=true ∧ (test i).testBit h=true := by simpa only [Nat.testBit_and,Bool.and_eq_true] using hz'
    exact (decodes i).mp a ▸ b
  · intro e
    refine ⟨cells v &&& test v,List.mem_ofFn.mpr ⟨v,rfl⟩,?_⟩
    simp [Nat.testBit_and,(decodes v).mpr rfl,e]

theorem choose_edge {n : Nat} (clsA clsB : Fin n → Nat) (edge : Fin n → Fin n → Nat)
    (h : Nat) (x y : Fin n) (hx : ∀ i,(clsA i).testBit h=true ↔ i=x)
    (hy : ∀ i,(clsB i).testBit h=true ↔ i=y) :
    (choose clsA (fun i => choose clsB (edge i))).testBit h=true ↔ (edge x y).testBit h=true :=
  (choose_hit _ _ h x hx).trans (choose_hit _ _ h y hy)

end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.project_hit
#print axioms HybridFiniteLift.HC.Vertical.choose_edge
