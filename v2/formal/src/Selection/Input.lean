import Universal.Sampling

namespace L128.Selection
open Erdos128 L128.Universal.Fill
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}

/-- The only imported mathematics in the weighted selection argument.
Balogh, Clemen and Lidický, Theorems 1.1 and 1.6, in their
equal-cardinality cases. Each edge has unit cost and is counted once.
The threshold in the order may depend on the chosen number of parts. -/
def Partitions : Prop :=
  ∀ j : ℕ, j=2 ∨ j=3 → ∃ n₀ : ℕ, ∀ (I : Type u) [Fintype I] (A : SimpleGraph I),
    TriangleFree A → n₀ ≤ Fintype.card I → j ∣ Fintype.card I →
    ∃ χ : I → Fin j,
      (∀ r, (∑ i, if χ i=r then (1:ℝ) else 0)=(Fintype.card I : ℝ)/j) ∧
      (∑ r, energy A (fun i => if χ i=r then 1 else 0)) ≤ (Fintype.card I : ℝ)^2/(4*(j:ℝ)^2)

end
end L128.Selection
#print axioms L128.Selection.Partitions
