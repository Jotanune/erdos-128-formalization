import Projection.Earn

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


/-- Positivity is quantified over arbitrary populations, including repetitions
and zero masses. The only array that contributes is reconstructed entrywise
from its integer factors. -/
theorem sum_positive {α : Type*} [Fintype α] {F : α→ℕ→ℕ→ℝ}
    (h : ∀ a,Positive.{u} (F a)) :
    Positive.{u} (fun i j=>∑ a,F a i j) := by
  intro I _ p φ
  simp only [avg_sum]
  exact Finset.sum_nonneg fun a _=>h a I p φ

theorem square_positive (f : ℕ→ℝ) : Positive.{u} (fun i j=>f i*f j) := by
  intro I _ p φ
  have he (i : I) := lawMean_smul p (fun j=>f (φ j)) (f (φ i))
  simp only [he]
  have hk : (fun i=>f (φ i)*lawMean p (fun j=>f (φ j))) =
      fun i=>lawMean p (fun j=>f (φ j))*f (φ i) := funext fun _=>mul_comm _ _
  rw [hk,lawMean_smul p (fun j=>f (φ j))]
  exact mul_self_nonneg _

def foldℤ : ℕ → (ℕ→ℤ) → ℤ
  | 0,_=>0
  | n+1,f=>foldℤ n f+f n

theorem fold_eq (n : ℕ) (f : ℕ→ℤ) : foldℤ n f=∑ i:Fin n,f i.val := by
  induction n with
  | zero=>simp [foldℤ]
  | succ n ih=>
    rw [foldℤ,ih,Fin.sum_univ_castSucc]
    rfl

structure Grid where
  cols : ℕ
  rank : ℕ
  x : Array ℤ
  entries : Array ℤ

namespace Grid
def zero : Grid := ⟨0,0,#[],#[]⟩
def coeff (b : Grid) (i j : ℕ) := b.x[i*b.rank+j]?.getD 0
def inner (b : Grid) (i j : ℕ) :=
  foldℤ b.rank fun k=>b.coeff i k*b.coeff j k
def read (b : Grid) (i j : ℕ) := b.entries[i*(i+1)/2+j]?.getD 0
def atPair (b : Grid) (i j : ℕ) :=
  if i<b.cols ∧ j<b.cols then (if i<j then b.read j i else b.read i j) else 0
def tests (b : Grid) :=
  each b.cols fun i=>each (i+1) fun j=>b.read i j==b.inner i j
def value (b : Grid) (k i : ℕ) : ℝ := if i<b.cols then b.coeff i k else 0

variable {b : Grid}
theorem correct (h : b.tests=true) (i j : ℕ) :
    (b.atPair i j:ℝ)=∑ k:Fin b.rank,b.value k i * b.value k j := by
  have eq (a u : ℕ) (ha : a<b.cols) (hu : u≤a) : (b.read a u:ℝ) =
      ∑ k:Fin b.rank,(b.coeff a k:ℝ)*b.coeff u k := by
    rw [beq_iff_eq.mp (each_iff.mp (each_iff.mp h _ ha) u (by omega)),inner,fold_eq]
    push_cast; rfl
  by_cases hi : i<b.cols
  · by_cases hj : j<b.cols
    · simp only [atPair,value,hi,hj,and_self,↓reduceIte]
      by_cases hl : i<j
      · rw [if_pos hl,eq j i hj hl.le]; exact Finset.sum_congr rfl fun _ _=>mul_comm _ _
      · rw [if_neg hl,eq i j hi (by omega)]
    · simp [atPair,value,hj]
  · simp [atPair,value,hi]

theorem positive (h : b.tests=true) : Positive.{u} (fun i j=>(b.atPair i j:ℝ)) := by
  simp only [correct h]
  exact sum_positive (F:=fun k:Fin b.rank=>fun i j=>b.value k i*b.value k j)
    fun k=>square_positive _
end Grid

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.sum_positive
#print axioms L128.Bound23.Price.Projection.square_positive
#print axioms L128.Bound23.Price.Projection.fold_eq
#print axioms L128.Bound23.Price.Projection.Grid.correct
#print axioms L128.Bound23.Price.Projection.Grid.positive
