import HexOrder
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon Vega
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}

abbrev Place := Fin 3 ⊕ Fin 3 ⊕ Fin 2
def west (i:Fin 3) : Place:=.inl i
def east (i:Fin 3) : Place:=.inr (.inl i)
def axis (i:Fin 2) : Place:=.inr (.inr i)
def mirror : Place→Place
  | .inl i=>east i
  | .inr (.inl i)=>west i
  | .inr (.inr i)=>axis (1-i)
def exchange (b : Bool) (x : Place):=if b then mirror x else x
def raw (i : Fin 9) (m : Bool) : Option Place :=
  ![none,some (west 0),some (east 1),none,some (west 1),some (east 0),none,
    some (if m then east 2 else axis 0),some (if m then west 2 else axis 1)] i
def seat (b : Bool) (i : Fin 9) (m : Bool):= (raw i m).map (exchange b)
def pole : Fin 3→Place→Bool
  | i,.inl j | i,.inr (.inl j)=>i==j
  | _,_=>false
def ringEdge : Place→Place→Bool
  | .inl i,.inr (.inl j) | .inr (.inl j),.inl i=>i != j
  | .inl _,.inr (.inr i) | .inr (.inr i),.inl _=>i==0
  | .inr (.inl _),.inr (.inr i) | .inr (.inr i),.inr (.inl _)=>i==1
  | .inr (.inr i),.inr (.inr j)=>i != j
  | _,_=>false
def fitted (i j : Fin 9) : Option Place→Option Place→Bool
  | none,none=>true
  | none,some q=>pole (centreColour i) q
  | some p,none=>pole (centreColour j) p
  | some p,some q=>ringEdge p q
def allowed (i j : Fin 9) (c d : Bool) :=
  j∈available i ∧ (i=6 → (j=7 ∨ j=8) → d=true) ∧
  (j=6 → (i=7 ∨ i=8) → c=true) ∧ ¬(c=true ∧ d=true)
instance (i j : Fin 9) (c d : Bool) : Decidable (allowed i j c d) := by
  unfold allowed;infer_instance
theorem fit : ∀ (i j : Fin 9) (c d b : Bool),allowed i j c d →
    fitted i j (seat b i c) (seat b j d)=true := by decide +kernel
theorem core_seat : ∀ b k i m,seat b (label k i) m=none ↔ inCore k i := by decide +kernel
theorem core_label : ∀ k, label k (core k)=6 ∧ label k (core (k+1))=7 ∧
    label k (core (k+2))=8 := by decide +kernel
theorem match_core : ∀ k i,label k i=6 ↔ i=core k:=by decide +kernel
theorem outside_tags : ∀ k i,(label k i=7 ∨ label k i=8) ↔
    i=core (k+1) ∨ i=core (k+2):=by decide +kernel

def attach (v : I) : Option Place→Sites I
  | none=>.inl v
  | some p=>.inr p
def contact (E : I→I→Prop) [DecidableRel E] (z x : I) := decide (E z x)
def route (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (k : Fin 3) (z : I)
    (b : Bool) (x : I) := seat b (label k (φ x)) (contact E z x)
def liftSite (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (k : Fin 3) (z : I)
    (b : Bool) (x : I) := attach x (route E φ k z b x)

omit [Fintype I] in
theorem fitted_cost {A : M I} (c : I→Fin 3) (i j : I) (l r : Fin 9)
    (left : c i=centreColour l) (right : c j=centreColour r)
    (u v : Option Place) (ok : fitted l r u v=true)
    (edge : u=none→v=none→A i j=1) :
    matrix A c (attach i u) (attach j v)=1 := by
  rcases u with _|u <;> rcases v with _|v
  · exact edge rfl rfl
  · rcases v with _|⟨_|_⟩ <;> simp [attach,matrix,left,fitted,pole] at ok ⊢ <;> exact ok
  · rcases u with _|⟨_|_⟩ <;> simp [attach,matrix,right,fitted,pole] at ok ⊢ <;> exact ok
  · rcases u with _|⟨_|_⟩ <;> rcases v with _|⟨_|_⟩ <;>
      simp [attach,matrix,fitted,ringEdge] at ok ⊢ <;> exact ok

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.fit
#print axioms SparseHalfSuite.Graphon.Third.Six.core_seat
#print axioms SparseHalfSuite.Graphon.Third.Six.core_label
#print axioms SparseHalfSuite.Graphon.Third.Six.match_core
#print axioms SparseHalfSuite.Graphon.Third.Six.outside_tags
#print axioms SparseHalfSuite.Graphon.Third.Six.fitted_cost
