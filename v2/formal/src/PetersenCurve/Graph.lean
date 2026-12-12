import PetersenCurve.Ring

/- Three pairs of opposite classes and four independent words. -/
namespace L128.PetersenCurve.Examples
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
abbrev Wing (n : ℕ) := Fin n ⊕ Fin n
abbrev Site (n : ℕ) := Fin 3 × Wing n
abbrev Label (n : ℕ) := Fin 4 ⊕ Site n

variable {n : ℕ}

def sees (u : Fin 4) (i : Fin 3) : Wing n → Prop
  | .inl _ => bit u i
  | .inr _ => ¬bit u i

def joined (b : ℕ) : Wing n → Wing n → Prop
  | .inl i, .inr j => shift b i j
  | .inr j, .inl i => shift b i j
  | _, _ => False

def paired (b : ℕ) (u v : Site n) := u.1=v.1 ∧ joined b u.2 v.2

def edges (b : ℕ) : Label n → Label n → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr v => sees x v.1 v.2
  | .inr v, .inl x => sees x v.1 v.2
  | .inr v, .inr u => paired b v u

def graph (n b : ℕ) : SimpleGraph (Label n) where
  Adj := edges b
  loopless := by
    rintro (x|⟨j,(v|v)⟩) <;> simp [edges,paired,joined]
  symm := by
    rintro (x|⟨j,(u|u)⟩) (y|⟨l,(v|v)⟩) <;>
      simp [edges,sees,paired,joined,eq_comm]

theorem no_link (b : ℕ) {u v : Site n} {x : Fin 4}
    (hu : sees x u.1 u.2) (hv : sees x v.1 v.2) : ¬paired b u v := by
  rintro ⟨eq,e⟩
  rw [eq] at hu
  cases a : u.2 <;> cases c : v.2 <;>
    simp [a,c,sees,joined] at hu hv e <;> contradiction

theorem no_three (n b : ℕ) : TriangleFree (graph n b) := by
  rintro (x|u) (y|v) (z|s) e f g
  · exact e
  · exact e
  · exact g
  · exact no_link b e g f
  · exact f
  · exact no_link b f e g
  · exact no_link b g f e
  · change paired b u v at e
    change paired b v s at f
    change paired b s u at g
    cases a : u.2 <;> cases c : v.2 <;> cases d : s.2 <;>
      simp [paired,a,c,d,joined] at e f g

end
end L128.PetersenCurve.Examples
#print axioms L128.PetersenCurve.Examples.no_three

