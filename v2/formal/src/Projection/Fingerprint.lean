import Universal.Terminal

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


abbrev Matrix := ℕ → ℕ → Bool
def Fits {n : ℕ} (G : SimpleGraph V) (x : Fin n→V) (a : Matrix) : Prop :=
  ∀ i j,a i.val j.val = true ↔ G.Adj (x i) (x j)

def accumulate : ℕ → (ℕ→ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => accumulate n f+f n

def deg (n : ℕ) (g : Matrix) (i : ℕ) :=
  accumulate n fun j=>if g i j then 1 else 0
def common (n : ℕ) (g : Matrix) (i j : ℕ) :=
  accumulate n fun k=>if g i k && g j k then 1 else 0
def score (n : ℕ) (g : Matrix) :=
  accumulate n fun i=>accumulate n fun j=>
    (1+127*deg n g i+17*deg n g j+3*common n g i j+(if g i j then 1 else 0))^4

theorem accumulate_eq (n : ℕ) (f : ℕ→ℕ) :
    accumulate n f = ∑ i : Fin n,f i.val := by
  induction n with
  | zero=>simp [accumulate]
  | succ n ih=>
    simp only [accumulate,ih,Fin.sum_univ_castSucc,Fin.val_last]
    rfl

theorem invariant {n : ℕ} {a b : Matrix} (σ : Equiv.Perm (Fin n))
    (h : ∀ i j : Fin n, a i.val j.val=b (σ i).val (σ j).val) :
    score n a = score n b := by
  have hd (i : Fin n) : deg n a i.val = deg n b (σ i).val := by
    unfold deg
    rw [accumulate_eq,accumulate_eq]
    exact Fintype.sum_equiv σ _ _ fun k=>by rw [h]
  have hc (i j : Fin n) : common n a i.val j.val = common n b (σ i).val (σ j).val := by
    unfold common
    rw [accumulate_eq,accumulate_eq]
    exact Fintype.sum_equiv σ _ _ fun k=>by rw [h,h]
  unfold score
  rw [accumulate_eq,accumulate_eq]
  apply Fintype.sum_equiv σ
  intro i
  rw [accumulate_eq,accumulate_eq]
  apply Fintype.sum_equiv σ
  intro j
  rw [hd,hd j,hc,h]

theorem both_fit {n : ℕ} {a b : Matrix} {x : Fin n→V} {τ σ : Equiv.Perm (Fin n)}
    (ha : Fits G (fun i=>x (τ i)) a) (hb : Fits G (fun i=>x (σ i)) b) :
    score n a=score n b := by
  apply invariant (τ.trans σ.symm)
  intro i j
  exact Bool.eq_iff_iff.mpr (by rw [ha,hb];simp)

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.accumulate_eq
#print axioms L128.Bound23.Price.Projection.invariant
#print axioms L128.Bound23.Price.Projection.both_fit
