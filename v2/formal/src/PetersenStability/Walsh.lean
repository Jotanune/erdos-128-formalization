import PetersenStability.Purchase
import PetersenCurve.Identification

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


def mark (b : Bool) (j : Fin 4) : Pattern := fun i=>if j=0 ∨ j=i.succ then b else !b

theorem mark_opp (b : Bool) (j : Fin 4) : mark (!b) j=negword (mark b j) := by
  funext i
  simp only [mark,negword]
  split_ifs <;> rfl

def pattern (a b c : Bool) : Pattern := fun i=>if i=0 then a else if i=1 then b else c

attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

theorem pattern_all (s : Pattern) : ∃b j,s=mark b j := by
  have E : ∀a b c,∃o j,pattern a b c=mark o j := by decide +kernel
  have h : s=pattern (s 0) (s 1) (s 2) := by
    funext i
    rcases (show i=0∨i=1∨i=2 by omega) with rfl|rfl|rfl <;> rfl
  rw [h]
  exact E _ _ _

theorem marks : ∀b c i j,mark b i=mark c j → b=c ∧ i=j := by decide +kernel

def signedRow (b : Bool) (j : Fin 4) (s : Pattern) : ℤ :=
  (if s=mark b j then 1 else 0)-(if s=mark (!b) j then 1 else 0)

def codeRow (s : Pattern) (i : Fin 3) (b : Bool) : ℤ :=
  2*(if s i=b then 1 else 0)-1

theorem finite_walsh : ∀b t j r,
    4*signedRow b j (mark t r) =
    (∑k,signedRow b k (mark t r))+(∑i,codeRow (mark t r) i (mark b j i)) := by
  decide +kernel

def point (b : Bool) (j : Fin 4) (s : Pattern) : ℝ := if s=mark b j then 1 else 0

theorem walsh (b : Bool) (j : Fin 4) (s : Pattern) :
    4*(point b j s-point (!b) j s) =
      (∑k, (point b k s-point (!b) k s))+(∑i, (2*light s (i,mark b j i)-1)) := by
  obtain ⟨t,r,rfl⟩:=pattern_all s
  have h:=congrArg (fun z:ℤ=>(z:ℝ)) (finite_walsh b t j r)
  push_cast at h
  simp only [signedRow,codeRow] at h
  push_cast at h
  exact h

theorem mark_sum (b : Bool) (s : Pattern) :
    (∑i,point b i s)+(∑i,point (!b) i s)=1 := by
  obtain ⟨t,r,rfl⟩:=pattern_all s
  have H (c : Bool) : (∑i,point c i (mark t r))=if t=c then 1 else 0 := by
    have e (i : Fin 4) : mark t r=mark c i ↔ t=c ∧ r=i :=
      ⟨marks _ _ _ _,by rintro ⟨rfl,rfl⟩; rfl⟩
    simp only [point,e]
    by_cases q:t=c <;> simp [q]
  rw [H,H]
  cases t <;> cases b <;> norm_num


end
end L128.PetersenStability
#print axioms L128.PetersenStability.pattern_all
#print axioms L128.PetersenStability.marks
#print axioms L128.PetersenStability.finite_walsh
#print axioms L128.PetersenStability.walsh
#print axioms L128.PetersenStability.mark_sum

