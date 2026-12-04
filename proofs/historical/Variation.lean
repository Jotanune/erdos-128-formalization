import Foundations
open Lean.Grind
namespace SparseHalf
variable {R : Type} [Field R]

inductive SplitTree (R X : Type) where
| leaf (x : X)
| fork (x : X) (p : R) (left right : SplitTree R X)

namespace SplitTree
variable {X : Type}
def root : SplitTree R X → X
  | leaf x | fork x _ _ _ => x

def terminal (F : X → R) : SplitTree R X → R
  | leaf x => F x
  | fork _ p l r => p * terminal F l + (1-p)*terminal F r

def accumulated (K : X → R → X → X → R) : SplitTree R X → R
  | leaf _ => 0
  | fork x p l r => K x p l.root r.root + p*accumulated K l + (1-p)*accumulated K r

def Valid (P : X → R → X → X → Prop) : SplitTree R X → Prop
  | leaf _ => True
  | fork x p l r => P x p l.root r.root ∧ Valid P l ∧ Valid P r

theorem telescope (T : SplitTree R X) (F : X → R) (K : X → R → X → X → R)
    (P : X → R → X → X → Prop) (h : Valid P T)
    (step : ∀ x p l r, P x p l r → p*F l + (1-p)*F r = F x + K x p l r) :
    terminal F T = F T.root + accumulated K T := by
  induction T with
  | leaf x => simp [terminal,root,accumulated]; grind
  | fork x p l r il ir =>
    obtain ⟨hl,ha,hb⟩ := h
    specialize il ha
    specialize ir hb
    have := step x p l.root r.root hl
    simp only [terminal,accumulated,root.eq_2]
    grind

def qv (x p l r : R) := p*((l-x)*(l-x))+(1-p)*((r-x)*(r-x))

theorem terminal_defect (T : SplitTree R R) (w : R)
    (law : Valid (fun x p l r => p*l+(1-p)*r=x) T) :
    accumulated qv T + terminal (fun x => x*(w-x)) T = T.root*(w-T.root) := by
  induction T with
  | leaf x => simp [accumulated,terminal,root]; grind
  | fork x p l r il ir =>
    obtain ⟨hm,ha,hb⟩ := law
    specialize il ha
    specialize ir hb
    change p*l.root+(1-p)*r.root=x at hm
    simp only [accumulated,terminal,root.eq_2,qv]
    grind

end SplitTree
#print axioms SplitTree.telescope
#print axioms SplitTree.terminal_defect
end SparseHalf
