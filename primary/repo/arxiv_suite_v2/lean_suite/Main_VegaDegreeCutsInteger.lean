import Main_VegaDegreeConvex

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree
open Cuts
variable {n m k : ℕ}

noncomputable def rationalRows (p : Fin m → Fin n → ℤ) (s : ℕ) (j : Fin m) (i : Fin n) : ℝ :=
  (p j i:ℝ)/s

abbrev CutTable (p : Fin m → Fin n → ℤ) (q : Fin k → Fin n → ℤ) (s t : ℕ)
    (g : Fin n) (bad : Fin m) (a b : Fin m → Fin k) : Prop :=
  0<s ∧ 0<t ∧ p bad g<0 ∧ (∀ j, 0≤q (a j) g) ∧
  (∀ j, j≠bad → ∀ i, q (a j) i*(s:ℤ)=p j i*(t:ℤ)) ∧ ∀ j i,
    (-p bad g)*q (a j) i*t + q (a j) g*p bad i*t =
      ((-p bad g)*t + q (a j) g*s)*q (b j) i

theorem finite_cut {p : Fin m → Fin n → ℤ} {q : Fin k → Fin n → ℤ} {s t : ℕ}
    {g : Fin n} {bad : Fin m} {a b : Fin m → Fin k}
    (cert : CutTable p q s t g bad a b) {w : V (Fin n)}
    (hw : Represents (rationalRows p s) w) (pos : 0 ≤ w g) : Represents (rationalRows q t) w := by
  obtain ⟨sp,tp,negative,good,kept,contact⟩:=cert
  have P : 0<(s:ℝ) := by exact_mod_cast sp
  have Q : 0<(t:ℝ) := by exact_mod_cast tp
  apply clip_representations _ _ w g bad a b hw pos
  · exact div_neg_of_neg_of_pos (by exact_mod_cast negative) P
  · intro j
    exact div_nonneg (by exact_mod_cast good j) Q.le
  · intro j diff i
    exact (div_eq_div_iff Q.ne' P.ne').mpr (by exact_mod_cast kept j diff i)
  · intro j i
    have eq : (- (p bad g:ℝ))*(q (a j) i:ℝ)*t + (q (a j) g:ℝ)*(p bad i:ℝ)*t =
        ((-(p bad g:ℝ))*t + (q (a j) g:ℝ)*s) * (q (b j) i:ℝ) := by
      exact_mod_cast contact j i
    unfold rationalRows
    field_simp [P.ne',Q.ne']
    linear_combination ((s:ℝ)^2*(t:ℝ)^2)*eq

abbrev SegmentTable (p : Fin m → Fin n → ℤ) (q : Fin k → Fin n → ℕ) (s t den : ℕ)
    (a b : Fin m → Fin k) (v : Fin m → ℕ) : Prop :=
  0 < s ∧ 0 < t ∧ 0 < den ∧ (∀ j, v j ≤ den) ∧ ∀ j i,
    p j i*t*den = ((den:ℤ)-v j)*q (a j) i*s+(v j:ℤ)*q (b j) i*s

theorem finite_segments {p : Fin m → Fin n → ℤ} {q : Fin k → Fin n → ℕ} {s t den : ℕ}
    {a b : Fin m → Fin k} {v : Fin m → ℕ} (cert : SegmentTable p q s t den a b v)
    {w : V (Fin n)} (hw : Represents (rationalRows p s) w) :
    Represents (fun r i => (q r i:ℝ)/t) w := by
  obtain ⟨sp,tp,dp,lim,segments⟩ := cert
  obtain ⟨θ,law,rep⟩ := hw
  have P : 0<(s:ℝ) := by exact_mod_cast sp
  have Q : 0<(t:ℝ) := by exact_mod_cast tp
  have D : 0<(den:ℝ) := by exact_mod_cast dp
  let z j : ℝ := (v j:ℝ)/den
  have bounds j : 0 ≤ z j ∧ z j ≤ 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) D.le,(div_le_one D).mpr (by exact_mod_cast lim j)⟩
  apply coalesce _ _ a b (fun j => θ j*(1-z j)) (fun j => θ j*z j)
    (fun j => ⟨mul_nonneg (law.1 j) (sub_nonneg.mpr (bounds j).2),mul_nonneg (law.1 j) (bounds j).1⟩)
  · have eq j : θ j*(1-z j)+θ j*z j=θ j := by ring
    simpa only [eq] using law.2
  · intro i
    have convert (j : Fin m) :
        (1-z j)*((q (a j) i:ℝ)/t) + z j*((q (b j) i:ℝ)/t) = rationalRows p s j i := by
      have eq : (p j i:ℝ)*t*den = ((den:ℝ)-v j)*q (a j) i*s+(v j:ℝ)*q (b j) i*s := by
        exact_mod_cast segments j i
      unfold rationalRows
      dsimp [z]
      field_simp [P.ne',Q.ne',D.ne']
      linarith only [eq]
    calc
      _ = ∑ j, θ j*rationalRows p s j i := by
        apply sum_congr rfl
        intro j _
        simp only [← mul_assoc, ← convert j]
        ring
      _ = _ := rep i

end SparseHalfSuite.VegaDegree
#print axioms SparseHalfSuite.VegaDegree.finite_cut
#print axioms SparseHalfSuite.VegaDegree.finite_segments
