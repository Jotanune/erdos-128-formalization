import ThirdBorderSmall
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Crown
open Vega Border Minimum PathStructure Regular DegreeReduction Cuts
noncomputable section
variable {n : ℕ}


/-- The order parameter is the Vega index minus two. -/
abbrev Core (n : ℕ) := Fin (n+2) ⊕ Fin (n+2) ⊕ Fin (n+1)
abbrev Site (n : ℕ) := Sites (Core n)
def red (i : Fin (n+2)) : Core n:=.inl i
def blue (i : Fin (n+2)) : Core n:=.inr (.inl i)
def green (i : Fin (n+1)) : Core n:=.inr (.inr i)
def zone : Core n→Fin 3
  | .inl _=>0
  | .inr (.inl _)=>1
  | .inr (.inr _)=>2

def position : Core n→Fin (3*(n+2)-1)
  | .inl i=>⟨i.val,by omega⟩
  | .inr (.inl i)=>⟨n+2+i.val,by omega⟩
  | .inr (.inr i)=>⟨2*(n+2)+i.val,by omega⟩

def cyclic (k i j : ℕ) : Bool :=
  decide ((i+k≤j ∧ j< i+2*k) ∨ (j+k≤ i ∧ i<j+2*k))
def andMatrix (k : ℕ) : M (Fin (3*k-1)) :=
  fun i j=>if cyclic k i j then 1 else 0
def base (n : ℕ) : M (Core n) :=
  fun i j=>andMatrix (n+2) (position i) (position j)
def graph (n : ℕ) : M (Site n) := matrix (base n) zone

/-- The even-order complete blow-up instance of Bedenknecht--Mota--
Reiher--Schacht, Theorem 1.2. It contains no weighted inputs. -/
def OrdinaryAndrasfai : Prop :=
  ∀ k : ℕ,1≤k → OrdinaryCore (andMatrix k)

theorem base_ordinary (n : ℕ) (bmrs : OrdinaryAndrasfai) : OrdinaryCore (base n) := by
  intro J _ _ _ φ even
  exact bmrs (n+2) (by omega) J (position ∘ φ) even

theorem symmetry (n : ℕ) : symm (base n) := by
  intro i j
  simp only [base,andMatrix,cyclic,or_comm]

theorem entries (n : ℕ) : ∀ i j,base n i j ∈ Set.Icc (0:ℝ) 1 := by
  intro i j
  unfold base andMatrix
  split <;> norm_num

theorem pure (i j : Core n) (eq : zone i=zone j) : base n i j=0 := by
  rcases i with i|i|i <;> rcases j with j|j|j <;>
    simp [zone,base,andMatrix,position,cyclic] at eq ⊢ <;> omega

theorem noTri (i j l : Core n) (a : 0<base n i j) (b : 0<base n i l) :
    base n j l=0 := by
  have bi:=(position i).isLt
  have bj:=(position j).isLt
  have bl:=(position l).isLt
  unfold base andMatrix cyclic at *
  simp only [decide_eq_true_eq] at *
  split at a <;> [skip;linarith]
  split at b <;> [skip;linarith]
  split <;> [omega;rfl]

theorem rb (i j : Fin (n+2)) : base n (red i) (blue j) = if i≤j then 1 else 0 := by
  simp only [base,andMatrix,cyclic,decide_eq_true_eq,position,red,blue]
  split <;> split <;> first | rfl | omega

theorem bg (i : Fin (n+2)) (j : Fin (n+1)) :
    base n (blue i) (green j) = if i.val≤j.val then 1 else 0 := by
  simp only [base,andMatrix,cyclic,decide_eq_true_eq,position,blue,green]
  split <;> split <;> first | rfl | omega

theorem gr (i : Fin (n+1)) (j : Fin (n+2)) :
    base n (green i) (red j) = if i.val<j.val then 1 else 0 := by
  simp only [base,andMatrix,cyclic,decide_eq_true_eq,position,red,green]
  split <;> split <;> first | rfl | omega

end
end SparseHalfSuite.Graphon.Third.Crown
#print axioms SparseHalfSuite.Graphon.Third.Crown.base_ordinary
#print axioms SparseHalfSuite.Graphon.Third.Crown.symmetry
#print axioms SparseHalfSuite.Graphon.Third.Crown.entries
#print axioms SparseHalfSuite.Graphon.Third.Crown.pure
#print axioms SparseHalfSuite.Graphon.Third.Crown.noTri
#print axioms SparseHalfSuite.Graphon.Third.Crown.rb
#print axioms SparseHalfSuite.Graphon.Third.Crown.bg
#print axioms SparseHalfSuite.Graphon.Third.Crown.gr
