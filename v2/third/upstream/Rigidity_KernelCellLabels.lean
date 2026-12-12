import Rigidity_KernelFourPrices
import Rigidity_KernelFibreMass

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
open FiniteRows
noncomputable section
variable {X : Type} [MeasurableSpace X]

def cellCode (a p q r s : Bool) : Fin 7 :=
  if a then if r then (if s then 5 else 3) else (if s then 4 else 2)
  else if p then 0 else if q then 1 else 6

def cellMap (A P Q r s : Set X) (x : X) : Fin 7 := by
  classical
  exact cellCode (decide (x∈A)) (decide (x∈P)) (decide (x∈Q)) (decide (x∈r)) (decide (x∈s))

theorem code_rule : ∀ a p q r s b t u v w : Bool,
    ¬ (a ∧ b) → ¬ ((p ∨ q) ∧ (t ∨ u)) →
    (p → b → v) → (q → b → w) → (t → a → r) → (u → a → s) →
    priceEdge (cellCode a p q r s) (cellCode b t u v w) := by decide

omit [MeasurableSpace X] in theorem cell_preimages (A P Q r s : Set X) (ap : Disjoint A P) (aq : Disjoint A Q) (pq : Disjoint P Q)
    (ra : r ⊆ A) (sa : s ⊆ A) :
    ∀ i : Fin 7, block (cellMap A P Q r s) i =
      (![P,Q,A \ (r ∪ s),r \ s,s \ r,r ∩ s,(A ∪ P ∪ Q)ᶜ] : Fin 7 → Set X) i := by
  classical
  intro i
  ext x
  have hp : x ∈ A → x ∈ P → False := fun ha hb => Set.disjoint_left.mp ap ha hb
  have hq : x ∈ A → x ∈ Q → False := fun ha hb => Set.disjoint_left.mp aq ha hb
  have h : x ∈ P → x ∈ Q → False := fun ha hb => Set.disjoint_left.mp pq ha hb
  have hr : x ∈ r → x ∈ A := @ra x
  have hs : x ∈ s → x ∈ A := @sa x
  fin_cases i <;>
    simp [block,cellMap,cellCode,ite_eq_iff,Fin.reduceFinMk] <;> tauto

theorem measurable_cellMap {A P Q r s : Set X}
    (a : MeasurableSet A) (p : MeasurableSet P) (q : MeasurableSet Q) (x : MeasurableSet r) (y : MeasurableSet s)
    (ap : Disjoint A P) (aq : Disjoint A Q) (pq : Disjoint P Q) (ra : r ⊆ A) (sa : s ⊆ A) :
    Measurable (cellMap A P Q r s) := by
  apply measurable_to_countable'
  intro i
  change MeasurableSet (block (cellMap A P Q r s) i)
  rw [cell_preimages A P Q r s ap aq pq ra sa]
  fin_cases i
  · exact p
  · exact q
  · exact a.diff (x.union y)
  · exact x.diff y
  · exact y.diff x
  · exact x.inter y
  · exact ((a.union p).union q).compl

theorem cell_domination (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hw : ∀ p, W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    {A P Q r s : Set X} (ind : stableSet μ W A) (outer : noEdges μ W (P ∪ Q) (P ∪ Q))
    (p : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ P → z.2 ∈ A → 0 < W z → z.2 ∈ r)
    (q : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ Q → z.2 ∈ A → 0 < W z → z.2 ∈ s) :
    W ≤ᵐ[μ.prod μ] fun z => Minimum.matrixOf priceEdge (cellMap A P Q r s z.1) (cellMap A P Q r s z.2) := by
  classical
  have pp := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae p
  have qq := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae q
  filter_upwards [sy,ind.2,outer,p,q,pp,qq] with z eq ii out p₁ q₁ p₂ q₂
  unfold Minimum.matrixOf
  split_ifs with edge
  · exact (hw z).2
  · by_contra! pos
    apply edge
    apply code_rule <;> simp only [decide_eq_true_eq]
    · exact fun ⟨a,b⟩ => (ne_of_gt pos) (ii a b)
    · exact fun ⟨a,b⟩ => out a b pos
    · exact fun a b => p₁ a b pos
    · exact fun a b => q₁ a b pos
    · exact fun a b => p₂ a b (eq ▸ pos)
    · exact fun a b => q₂ a b (eq ▸ pos)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.code_rule
#print axioms SparseHalfSuite.Graphon.cell_preimages
#print axioms SparseHalfSuite.Graphon.measurable_cellMap
#print axioms SparseHalfSuite.Graphon.cell_domination

