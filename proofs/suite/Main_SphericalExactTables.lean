import Model_Gram
import R2_Controls
open Finset R3Spectral
namespace SparseHalfSuite.SphericalExact
open FiniteCheck SpectralReplay
def adj (g : Graph) {n : ℕ} (i j : Fin n) : Bool := g.adj i j
def value (g : Graph) {n : ℕ} (i j : Fin n) : ℤ := if adj g i j then 1 else 0
def delta {n : ℕ} (i j : Fin n) : ℤ := if i=j then 1 else 0
def signed (side : ℕ) {n : ℕ} (i : Fin n) : ℤ := if side.testBit i then 1 else -1
def centered (g : Graph) (n : ℕ) (d t : ℤ) (i j : Fin n) : ℤ :=
  n*(value g i j+t*delta i j)-(d+t)
def Equalities (g : Graph) (n side : ℕ) (d t r b : ℤ) : Prop :=
  (∀ i j : Fin n,adj g i j=adj g j i) ∧
  (∀ i : Fin n, (∑ j,value g i j)=d) ∧
  (∀ i : Fin n,(∑ j,value g i j*signed side j)= -t*signed side i) ∧
  ∀ i j : Fin n,(n:ℤ)^2*(r+t)*(value g i j+t*delta i j)=
    (∑ l,centered g n d t l i*centered g n d t l j)+b

instance (g : Graph) (n side : ℕ) (d t r b : ℤ) : Decidable (Equalities g n side d t r b) := by
  unfold Equalities;infer_instance
theorem clebsch_table : Equalities R2Controls.g0 16 26985 5 3 1 512 := by decide +kernel
end SparseHalfSuite.SphericalExact
#print axioms SparseHalfSuite.SphericalExact.clebsch_table
