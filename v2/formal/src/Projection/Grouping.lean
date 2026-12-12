import Projection.Wide
import Verify.Split

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


abbrev Sym (r : ℕ) := Equiv.Perm (Fin r)
abbrev Three (r s t : ℕ) := Sym r × Sym s × Sym t
variable {r s t : ℕ}

def joinPerm {p q : ℕ} (a : Sym p) (b : Sym q) : Sym (p+q) where
  toFun := Fin.append (fun i=>Fin.castAdd q (a i)) (fun j=>Fin.natAdd p (b j))
  invFun := Fin.append (fun i=>Fin.castAdd q (a.symm i)) (fun j=>Fin.natAdd p (b.symm j))
  left_inv := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp
  right_inv := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp

@[simp] theorem join_left {p q : ℕ} (a : Sym p) (b : Sym q) (i : Fin p) :
    joinPerm a b (Fin.castAdd q i) = Fin.castAdd q (a i) :=
  by simp [joinPerm]

@[simp] theorem join_right {p q : ℕ} (a : Sym p) (b : Sym q) (i : Fin q) :
    joinPerm a b (Fin.natAdd p i) = Fin.natAdd p (b i) :=
  by simp [joinPerm]

theorem leftVal {p : ℕ} (q : ℕ) (i : Fin p) : (Fin.castAdd q i).val = i.val := rfl
theorem rightVal {q : ℕ} (p : ℕ) (i : Fin q) : (Fin.natAdd p i).val = p+i.val := rfl

theorem join_injective {p q : ℕ} {a c : Sym p} {b d : Sym q}
    (h : joinPerm a b = joinPerm c d) : a=c ∧ b=d := by
  constructor
  · ext i
    have hu := congrArg (fun σ : Sym (p+q)=>(σ (Fin.castAdd q i)).val) h
    simpa only [join_left] using hu
  · ext i
    have hu := congrArg (fun σ : Sym (p+q)=>(σ (Fin.natAdd p i)).val) h
    simp only [join_right,rightVal] at hu
    exact Nat.add_left_cancel hu

def blocks (z : Three r s t) : Sym (r+(s+t)) :=
  joinPerm z.1 (joinPerm z.2.1 z.2.2)

theorem blocks_injective : Function.Injective (blocks (r:=r) (s:=s) (t:=t)) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  obtain ⟨rfl,h'⟩ := join_injective (show joinPerm a (joinPerm b c)=joinPerm d (joinPerm e f) from h)
  obtain ⟨rfl,rfl⟩ := join_injective h'
  rfl

def zone (r s k : ℕ) := if k<r then 0 else if k<r+s then 1 else 2

theorem stable (z : Three r s t) (k : Fin (r+(s+t))) :
    zone r s (blocks z k).val = zone r s k.val := by
  refine Fin.addCases ?_ ?_ k
  · intro j
    simp only [blocks,join_left,zone,leftVal]
    split_ifs <;> first | rfl | omega
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp only [blocks,join_right,join_left,zone,rightVal,leftVal]
      split_ifs <;> first | rfl | omega
    · intro i
      simp only [blocks,join_right,zone,rightVal]
      split_ifs <;> first | rfl | omega

def slotCode (r s t d : ℕ) :=
  accumulate (r+(s+t)) fun i=>zone r s (rev d i)*3^i

def ordered (r s t : ℕ) : ℕ → List ℕ→Bool
  | _,[]=>true
  | k,d::ds=>decide (k≤slotCode r s t d) && ordered r s t (slotCode r s t d+1) ds

def design (r s t : ℕ) (ds : List ℕ) : Bool :=
  (ds.length*(r.factorial*(s.factorial*t.factorial)) == (r+(s+t)).factorial) &&
    ds.all (testsPerm (r+(s+t))) && ordered r s t 0 ds

theorem ordered_codes {ds : List ℕ} {k : ℕ} (h : ordered r s t k ds=true) :
    (∀ d ∈ ds,k ≤ slotCode r s t d) ∧ List.Pairwise (fun a b=>slotCode r s t a<slotCode r s t b) ds := by
  induction ds generalizing k with
  | nil=>simp
  | cons d ds ih=>
    rw [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hl,ht⟩:=ih h.2
    rw [List.pairwise_cons]
    refine ⟨?_,fun a ha=>hl a ha,ht⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.1
    · exact h.1.trans (Nat.le_of_lt (hl a ha))

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.join_left
#print axioms L128.Bound23.Price.Projection.join_right
#print axioms L128.Bound23.Price.Projection.join_injective
#print axioms L128.Bound23.Price.Projection.blocks_injective
#print axioms L128.Bound23.Price.Projection.stable
#print axioms L128.Bound23.Price.Projection.ordered_codes
