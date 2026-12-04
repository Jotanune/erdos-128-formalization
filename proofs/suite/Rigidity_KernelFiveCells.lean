import Rigidity_KernelPairBounds
import Rigidity_RestoreModels

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
open FiniteCheck
noncomputable section
variable {X : Type} [MeasurableSpace X]

def pentCode (a p q s : Bool) : Fin 5 :=
  if a then (if s then 0 else 3) else if p then 1 else if q then 2 else 4

def pentMap (A P Q s : Set X) (x : X) : Fin 5 := by
  classical
  exact pentCode (decide (x∈A)) (decide (x∈P)) (decide (x∈Q)) (decide (x∈s))

theorem pent_rule : ∀ a p q s b t u v : Bool,
    ¬ (a ∧ b) → ¬ (p ∧ q) → ¬ (t ∧ u) →
    (¬a → ¬b → ((p ∧ u) ∨ (q ∧ t))) →
    (p → b → v) → (q → b → ¬v) → (t → a → s) → (u → a → ¬s) →
    Pentagon.adjacent (pentCode a p q s) (pentCode b t u v) = true := by
  let valid (a p q s b t u v : Bool) :=
    !(a && b) && !(p && q) && !(t && u) && (a || b || (p && u) || (q && t)) &&
    (!(p && b) || v) && (!(q && b) || !v) && (!(t && a) || s) && (!(u && a) || !s)
  have table : ∀ a p q s b t u v : Bool, valid a p q s b t u v = true →
      Pentagon.adjacent (pentCode a p q s) (pentCode b t u v) = true := by decide
  intro a p q s b t u v ac pq tu ext p₁ q₁ p₂ q₂
  apply table
  have neg (k : Bool) : (!k) = true ↔ ¬ k = true := by cases k <;> decide
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,neg]
  refine ⟨⟨⟨⟨⟨⟨⟨ac,pq⟩,tu⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · by_cases ax : a = true
    · exact Or.inl (Or.inl (Or.inl ax))
    by_cases bx : b = true
    · exact Or.inl (Or.inl (Or.inr bx))
    exact (ext ax bx).elim (fun h => Or.inl (Or.inr h)) Or.inr
  · exact or_iff_not_imp_left.mpr fun h => p₁ (not_not.mp h).1 (not_not.mp h).2
  · exact or_iff_not_imp_left.mpr fun h => q₁ (not_not.mp h).1 (not_not.mp h).2
  · exact or_iff_not_imp_left.mpr fun h => p₂ (not_not.mp h).1 (not_not.mp h).2
  · exact or_iff_not_imp_left.mpr fun h => q₂ (not_not.mp h).1 (not_not.mp h).2

omit [MeasurableSpace X] in theorem pent_preimages {A P Q s : Set X}
    (ap : Disjoint A P) (aq : Disjoint A Q) (pq : Disjoint P Q) (sa : s ⊆ A) :
    ∀ i : Fin 5, block (pentMap A P Q s) i =
      (![s,P,Q,A \ s,(A ∪ P ∪ Q)ᶜ] : Fin 5 → Set X) i := by
  classical
  intro i
  ext x
  have hp : x ∈ A → x ∈ P → False := fun h k => disjoint_left.mp ap h k
  have hq : x ∈ A → x ∈ Q → False := fun h k => disjoint_left.mp aq h k
  have h : x ∈ P → x ∈ Q → False := fun a b => disjoint_left.mp pq a b
  have hs : x ∈ s → x ∈ A := @sa x
  fin_cases i <;> simp [block,pentMap,pentCode,ite_eq_iff,Fin.reduceFinMk] <;> tauto

theorem balanced_pentMap (μ : Measure X) [IsProbabilityMeasure μ] {A P Q s : Set X}
    (ma : MeasurableSet A) (mp : MeasurableSet P) (mq : MeasurableSet Q) (ms : MeasurableSet s)
    (ap : Disjoint A P) (aq : Disjoint A Q) (pq : Disjoint P Q) (sa : s ⊆ A)
    (a : μ.real A = 2/5) (p : μ.real P = 1/5) (q : μ.real Q = 1/5) (m : μ.real s = 1/5) :
    Measurable (pentMap A P Q s) ∧ partMass μ (pentMap A P Q s) = Regular.uniform (Fin 5) := by
  have blocks := pent_preimages ap aq pq sa
  constructor
  · apply measurable_to_countable'
    intro i
    change MeasurableSet (block _ i)
    rw [blocks]
    fin_cases i
    · exact ms
    · exact mp
    · exact mq
    · exact ma.diff ms
    · exact ((ma.union mp).union mq).compl
  · have c := measureReal_add_measureReal_compl (μ := μ) ((ma.union mp).union mq)
    rw [measureReal_union (disjoint_union_left.mpr ⟨aq,pq⟩) mq,measureReal_union ap mp,a,p,q] at c
    ext i
    unfold partMass
    rw [blocks]
    have d := measureReal_diff (μ := μ) sa ms
    fin_cases i <;> norm_num [Regular.uniform,Regular.orderR,Fin.reduceFinMk,a,p,q,m] at * <;> linarith

theorem pent_domination (μ : Measure X) {W : X × X → ℝ}
    (hw : ∀ p, W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap) [IsFiniteMeasure μ]
    {A P Q s : Set X} (ind : stableSet μ W A) (pq : Disjoint P Q)
    (ext : ∀ᵐ z ∂(μ.prod μ), z.1 ∉ A → z.2 ∉ A → 0 < W z →
      ((z.1 ∈ P ∧ z.2 ∈ Q) ∨ (z.1 ∈ Q ∧ z.2 ∈ P)))
    (p : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ P → z.2 ∈ A → 0 < W z → z.2 ∈ s)
    (q : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ Q → z.2 ∈ A → 0 < W z → z.2 ∉ s) :
    W ≤ᵐ[μ.prod μ] fun z => realMatrix Pentagon.adjacent (pentMap A P Q s z.1) (pentMap A P Q s z.2) := by
  classical
  have pp := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae p
  have qq := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae q
  filter_upwards [sy,ind.2,ext,p,q,pp,qq] with z eq ii out p₁ q₁ p₂ q₂
  unfold realMatrix
  split_ifs with edge
  · exact (hw z).2
  · by_contra! pos
    apply edge
    apply pent_rule <;> simp only [decide_eq_true_eq]
    · exact fun ⟨a,b⟩ => (ne_of_gt pos) (ii a b)
    · exact fun ⟨a,b⟩ => disjoint_left.mp pq a b
    · exact fun ⟨a,b⟩ => disjoint_left.mp pq a b
    · exact fun a b => out a b pos
    · exact fun a b => p₁ a b pos
    · exact fun a b => q₁ a b pos
    · exact fun a b => p₂ a b (eq ▸ pos)
    · exact fun a b => q₂ a b (eq ▸ pos)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.pent_rule
#print axioms SparseHalfSuite.Graphon.pent_preimages
#print axioms SparseHalfSuite.Graphon.balanced_pentMap
#print axioms SparseHalfSuite.Graphon.pent_domination

