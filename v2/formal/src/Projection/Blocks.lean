import Projection.Square

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


structure Blocks where
  radix : ℕ
  grids : Array Grid
namespace Blocks
def cost (k : Blocks) (i j : ℕ) : ℤ :=
  if i/k.radix=j/k.radix then
    (k.grids[i/k.radix]?.getD Grid.zero).atPair (i%k.radix) (j%k.radix)
  else 0

def test (k : Blocks) (l u : ℕ) :=
  each (u-l) fun d=>(k.grids[l+d]?.getD Grid.zero).tests
def Marked (k : Blocks) (l u : ℕ) :=
  ∀ i,l≤i→i<u→(k.grids[i]?.getD Grid.zero).tests=true
def atom (k : Blocks) (b : Fin k.grids.size) (i j : ℕ) : ℝ :=
  if i/k.radix=b.val ∧ j/k.radix=b.val then
    (k.grids[b.val]?.getD Grid.zero).atPair (i%k.radix) (j%k.radix)
  else 0

variable {k : Blocks} {l t u : ℕ}
theorem marked (h : k.test l u=true) : k.Marked l u := by
  intro i hl hu
  have he:=each_iff.mp h (i-l) (by omega)
  rw [Nat.add_sub_of_le hl] at he
  exact he

theorem Marked.join (h : k.Marked l t) (f : k.Marked t u) : k.Marked l u := by
  intro i hl hu
  rcases lt_or_ge i t with he|he
  · exact h i hl he
  · exact f i he hu

theorem split (k : Blocks) (i j : ℕ) : (k.cost i j:ℝ)=∑ b,k.atom b i j := by
  by_cases h : i/k.radix<k.grids.size
  · let b : Fin k.grids.size:=⟨_,h⟩
    rw [Finset.sum_eq_single b]
    · simp [cost,atom,b,eq_comm]
    · intro a _ ha
      have hh : i/k.radix≠a.val:= fun he=>ha (Fin.ext he.symm)
      simp [atom,hh]
    · simp
  · have hh (a : Fin k.grids.size) : i/k.radix≠a.val := by omega
    simp [atom,cost,hh,Array.getElem?_eq_none (le_of_not_gt h),Grid.zero,Grid.atPair]

theorem atom_positive (h : k.Marked 0 k.grids.size) (b : Fin k.grids.size) :
    Positive.{u} (k.atom b) := by
  let g:=k.grids[b.val]?.getD Grid.zero
  let φ (t : Fin g.rank) (i : ℕ) := if i/k.radix=b.val then g.value t (i%k.radix) else 0
  have hd : k.atom b = fun i j=>∑ t:Fin g.rank,φ t i*φ t j := by
    funext i j
    by_cases hi : i/k.radix=b.val
    · by_cases hj : j/k.radix=b.val
      · simp only [atom,φ,hi,hj,true_and,↓reduceIte]
        exact Grid.correct (h b (Nat.zero_le b) b.isLt) _ _
      · simp [atom,φ,hj]
    · simp [atom,φ,hi]
  rw [hd]
  exact sum_positive (F:=fun t:Fin g.rank=>fun i j=>φ t i*φ t j)
    fun t=>square_positive _

theorem positive (h : k.Marked 0 k.grids.size) : Positive.{u} (fun i j=>(k.cost i j:ℝ)) := by
  simp only [Blocks.split]
  exact sum_positive (F:=fun b=>k.atom b) (atom_positive h)
end Blocks

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Blocks.marked
#print axioms L128.Bound23.Price.Projection.Blocks.Marked.join
#print axioms L128.Bound23.Price.Projection.Blocks.split
#print axioms L128.Bound23.Price.Projection.Blocks.atom_positive
#print axioms L128.Bound23.Price.Projection.Blocks.positive
