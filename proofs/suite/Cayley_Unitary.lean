import Cayley_CharacterSpaces
open Finset ComplexConjugate
namespace SparseHalfSuite.Regular
noncomputable section
variable {G I : Type} [Group G]

structure HermitianPairing (I : Type) where
  B : (I→ℂ)→(I→ℂ)→ℂ
  add : ∀ x y v,B (x+y) v=B x v+B y v
  scale : ∀ (a b : ℂ) x y,B (a • x) (b • y)=a*(conj b)*B x y
  definite : ∀ x,x≠0 → B x x≠0

def averaged [Fintype G] [Fintype I] (π : LinearAction G I) (x y : I→ℂ) :=
  ∑ g : G,∑ i,π.op g x i*conj (π.op g y i)

def unitaryPairing [Fintype G] [Fintype I] (π : LinearAction G I) : HermitianPairing I where
  B := averaged π
  add x y v := by simp [averaged,add_mul,sum_add_distrib]
  scale a b x y := by
    unfold averaged
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum]
    apply sum_congr rfl;intro g _
    apply sum_congr rfl;intro i _;ring
  definite x nz := by
    obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by by_contra! h;apply nz;funext i;exact h i
    have non g j := Complex.normSq_nonneg (π.op g x j)
    have one : 0<∑ j,Complex.normSq (π.op 1 x j) :=
      (Complex.normSq_pos.mpr hi).trans_le (by rw [π.one];exact single_le_sum (fun j _=>Complex.normSq_nonneg _) (mem_univ i))
    have all : 0<∑ g : G,∑ j,Complex.normSq (π.op g x j) :=
      one.trans_le (single_le_sum (fun g _=>sum_nonneg (fun j _=>non g j)) (mem_univ 1))
    have realPart : (averaged π x x).re=∑ g : G,∑ j,Complex.normSq (π.op g x j) := by
      simp [averaged,Complex.mul_conj]
    intro z;rw [z,Complex.zero_re] at realPart;linarith

def IsUnitary (π : LinearAction G I) (B : HermitianPairing I) :=
  ∀ g x y,B.B (π.op g x) (π.op g y)=B.B x y

theorem averaging_invariant [Fintype G] [Fintype I] (π : LinearAction G I) :
    IsUnitary π (unitaryPairing π) := by
  intro g x y
  change (∑ h : G,∑ i,π.op h (π.op g x) i*conj (π.op h (π.op g y) i))=averaged π x y
  simp only [←π.mul,averaged]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun h=>∑ i,π.op h x i*conj (π.op h y i))

theorem unit_eigenvalue (π : LinearAction G I) (B : HermitianPairing I) (unitary : IsUnitary π B)
    {g : G} {x : I→ℂ} (nz : x≠0) {z : ℂ} (mode : π.op g x=z • x) : z*conj z=1 := by
  have inv := unitary g x x;rw [mode,B.scale] at inv
  exact mul_right_cancel₀ (B.definite _ nz) (inv.trans (one_mul _).symm)

theorem separate_characters (π : LinearAction G I) (B : HermitianPairing I) (unitary : IsUnitary π B)
    {g : G} {z a : ℂ} (unit : z*conj z=1) (distinct : a≠1) {u v : I→ℂ}
    (ume : π.op g u=(a*z) • u) (vme : π.op g v=z • v) : B.B u v=0 := by
  have val := unitary g u v
  rw [ume,vme,B.scale,mul_assoc a z,unit,mul_one] at val
  have product : (a-1)*B.B u v=0 := by linear_combination val
  exact (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr distinct)

end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.averaging_invariant
#print axioms SparseHalfSuite.Regular.unit_eigenvalue
#print axioms SparseHalfSuite.Regular.separate_characters
