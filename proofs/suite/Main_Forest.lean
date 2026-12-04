import Main_Cuts
namespace SparseHalfSuite.Forest
noncomputable section
abbrev Point := Fin 4 → ℝ
structure Box where
  lower : Fin 4 → ℚ
  upper : Fin 4 → ℚ
def InBox (p : Point) (b : Box) := ∀ j,(b.lower j:ℝ)≤p j ∧ p j≤(b.upper j:ℝ)

inductive Partition (α : Type) where
  | leaf (label : α)
  | split (axis : Fin 4) (q : ℚ) (left right : Partition α)
def leftBox (b : Box) (j : Fin 4) (cut : ℚ) : Box := ⟨b.lower,Function.update b.upper j cut⟩
def rightBox (b : Box) (j : Fin 4) (cut : ℚ) : Box := ⟨Function.update b.lower j cut,b.upper⟩

def AllLeaves {α : Type} (P : Box→α→Prop) (b : Box) : Partition α → Prop
  | .leaf l => P b l
  | .split j c l r => AllLeaves P (leftBox b j c) l ∧ AllLeaves P (rightBox b j c) r

theorem cover {α : Type} {P : Box→α→Prop} (tree : Partition α) (b : Box)
    (all : AllLeaves P b tree) {p : Point} (hp : InBox p b) :
    ∃ cell label,InBox p cell ∧ P cell label := by
  induction tree generalizing b with
  | leaf label => exact ⟨b,label,hp,all⟩
  | split j c l r ihl ihr =>
    by_cases h : p j ≤ (c:ℝ)
    · apply ihl _ all.1
      intro i
      by_cases eq : i=j
      · subst i;exact ⟨(hp j).1,by simpa [leftBox] using h⟩
      · simpa [leftBox,Function.update_of_ne eq] using hp i
    · apply ihr _ all.2
      intro i
      by_cases eq : i=j
      · subst i;exact ⟨by simpa [rightBox] using le_of_not_ge h,(hp j).2⟩
      · simpa [rightBox,Function.update_of_ne eq] using hp i

/-- h bounds the nominal denominator height and l bounds the absolute first-order drift.
The extra strict power of two leaves a strict sign after moving the target. -/
theorem dyadic_sign {N h l : ℕ} (sep : h+l<N) {nominal moved : ℝ}
    (gap : 1/(2:ℝ)^h ≤ nominal) (drift : |moved-nominal| ≤ (2:ℝ)^l/(2:ℝ)^N) :
    0<moved := by
  have cmp := pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) sep
  rw [pow_add] at cmp
  have loss : (2:ℝ)^l/(2:ℝ)^N < 1/(2:ℝ)^h := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [cmp]
  have low := neg_abs_le (moved-nominal)
  linarith

structure Height where
  denom : ℕ
  drift : ℕ
def Fits (h : Height) (N : ℕ) := h.denom+h.drift<N

/-- The three rational receipts bound the *sum* of height and drift. -/
theorem ledger {h : Height} (row : h.denom+h.drift≤265908 ∨ h.denom+h.drift≤6272614 ∨
    h.denom+h.drift≤359183) : Fits h 7000000 := by unfold Fits;omega

/-- A nonnegative Farkas combination cannot take a strictly negative value at a feasible point. -/
theorem farkas {ι : Type} [Fintype ι] (mult row : ι→ℝ) (positive : ∀ i,0≤mult i)
    (negative : ∑ i,mult i*row i<0) : ∃ i,row i<0 := by
  by_contra! h
  exact (not_lt_of_ge (Finset.sum_nonneg (fun i _=>mul_nonneg (positive i) (h i)))) negative

/-- Nominal and displaced comparison functions are permitted to vary by leaf and point.
Consequently the uniform exponent proves a pointwise strict result, including boundaries. -/
theorem uniform_replay {α : Type} (tree : Partition α) (root : Box)
    (height : α→Height) (nominal moved : α→Point→ℝ)
    (receipt : AllLeaves (fun cell l=> Fits (height l) 7000000 ∧
      ∀ p,InBox p cell → 1/(2:ℝ)^(height l).denom ≤ nominal l p ∧
      |moved l p-nominal l p| ≤ (2:ℝ)^(height l).drift/(2:ℝ)^7000000) root tree)
    (p : Point) (inside : InBox p root) : ∃ l,0<moved l p := by
  obtain ⟨cell,l,hp,fit,guards⟩ := cover tree root receipt inside
  obtain ⟨gap,drift⟩ := guards p hp
  exact ⟨l,dyadic_sign fit gap drift⟩
end
end SparseHalfSuite.Forest
#print axioms SparseHalfSuite.Forest.cover
#print axioms SparseHalfSuite.Forest.dyadic_sign
#print axioms SparseHalfSuite.Forest.ledger
#print axioms SparseHalfSuite.Forest.farkas
#print axioms SparseHalfSuite.Forest.uniform_replay
