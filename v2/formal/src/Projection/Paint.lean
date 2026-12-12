import Projection.Anchor

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


def blue (n : ℕ) (g : Matrix) (tag : ℕ → Bool) (i : ℕ) :=
  accumulate n fun j=>if g i j && tag j then 1 else 0

/-- Coloured fingerprints are constant along isomorphisms. No injectivity
assumption is needed to justify a feature of a conditional square. -/
def coloured (n : ℕ) (g : Matrix) (tag : ℕ → Bool) :=
  let v := fun i=>deg n g i + (if tag i then 13 else 0) + 19*blue n g tag i
  accumulate n fun i=>accumulate n fun j=>
    (1+127*v i+17*v j+3*common n g i j+(if g i j then 1 else 0))^4

theorem painted {n : ℕ} {a b : Matrix} {tag lab : ℕ → Bool} (σ : Sym n)
    (h : ∀ i j : Fin n, a i.val j.val=b (σ i).val (σ j).val)
    (ht : ∀ i : Fin n,tag i.val=lab (σ i).val) :
    coloured n a tag = coloured n b lab := by
  have hd (i : Fin n) : deg n a i.val = deg n b (σ i).val := by
    unfold deg
    rw [accumulate_eq,accumulate_eq]
    exact Fintype.sum_equiv σ _ _ fun k=>by rw [h]
  have hb (i : Fin n) : blue n a tag i.val = blue n b lab (σ i).val := by
    unfold blue
    rw [accumulate_eq,accumulate_eq]
    exact Fintype.sum_equiv σ _ _ fun k=>by rw [h,ht]
  have hc (i j : Fin n) : common n a i.val j.val = common n b (σ i).val (σ j).val := by
    unfold common
    rw [accumulate_eq,accumulate_eq]
    exact Fintype.sum_equiv σ _ _ fun k=>by rw [h,h]
  unfold coloured
  dsimp only
  rw [accumulate_eq,accumulate_eq]
  apply Fintype.sum_equiv σ
  intro i
  rw [accumulate_eq,accumulate_eq]
  apply Fintype.sum_equiv σ
  intro j
  rw [hd,hd j,hc,h,ht,ht j,hb,hb j]

def bitsOf : ℕ → (ℕ→ℕ) → ℕ
  | 0,_=>0
  | m+1,φ=>bitsOf m φ ||| 2^(φ m)
theorem hits (m : ℕ) (φ : ℕ→ℕ) (k : ℕ) :
    (bitsOf m φ).testBit k=true ↔ ∃ j : Fin m,k=φ j.val := by
  induction m with
  | zero=>simp [bitsOf]
  | succ m ih=>
    rw [bitsOf,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_two_pow]
    have he : (∃ j : Fin (m+1),k=φ j.val) ↔ (∃ j : Fin m,k=φ j.val) ∨ k=φ m := by
      constructor
      · rintro ⟨j,hj⟩
        by_cases ht : j.val<m
        · exact Or.inl ⟨⟨j,ht⟩,hj⟩
        · rw [show j.val=m by omega] at hj; exact Or.inr hj
      · rintro (⟨j,hj⟩|hj)
        · exact ⟨j.castSucc,hj⟩
        · exact ⟨Fin.last m,hj⟩
    rw [he]
    simp [eq_comm]

structure Finder where
  offsets : Array ℕ
  values : Array ℕ
def Finder.code (t : Finder) (x : ℕ) :=
  let b:=t.offsets.size
  t.values[((x/b)+t.offsets[x%b]?.getD 0)%t.values.size]?.getD 0

def badge (t : Finder) (G : SimpleGraph V) {r m : ℕ}
    (a : Fin r → V) (x : Fin m → V) :=
  t.code (coloured (r+m) (adjacency G (Fin.append a x)) fun i=>decide (r≤i))

theorem badge_fixed (t : Finder) (G : SimpleGraph V) {r m : ℕ}
    (a : Fin r → V) (x : Fin m → V) (σ : Sym r) (τ : Sym m) :
    badge t G (fun i=>a (σ i)) (fun i=>x (τ i))=badge t G a x := by
  have ha (i : Fin (r+m)) : Fin.append (fun j=>a (σ j)) (fun j=>x (τ j)) i =
      Fin.append a x (joinPerm σ τ i) := by
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp
  unfold badge
  apply congrArg
  apply painted (joinPerm σ τ)
  · intro i j
    apply Bool.eq_iff_iff.mpr
    rw [adjacency_fits,adjacency_fits,ha,ha]
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp only [join_left,leftVal];simp;omega
    · intro j; simp only [join_right,rightVal];simp

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.painted
#print axioms L128.Bound23.Price.Projection.hits
#print axioms L128.Bound23.Price.Projection.badge_fixed
