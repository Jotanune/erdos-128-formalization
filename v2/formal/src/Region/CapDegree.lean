import Region.RazDensity

/-! The two neighbourhood halves impose a degree cap depending on density. -/
noncomputable section
namespace L128
open Erdos128 Universal Universal.Fill
open scoped Classical
theorem neighbour_pair {x E U : ℝ} (hu : x < 1/2)
    (P : ∀ s k : ℝ, (0 ≤ s ∧ s ≤ 1) → (0 ≤ s+k ∧ s+k ≤ 1) →
      s*1+k*x = 1/2 → 1/50 < s^2*E + s*k*U) :
    (4/25)*(1-x)^2 < (1-2*x)*(2*E) := by
  have hd : 0 < 1-x := by linarith
  let a := (1/2)/(1-x)
  let b := (1/2-x)/(1-x)
  have ha : 0 ≤ a ∧ a ≤ 1 :=
    ⟨div_nonneg (by norm_num) hd.le,(div_le_one hd).mpr (by linarith)⟩
  have hb : 0 ≤ b ∧ b ≤ 1 :=
    ⟨div_nonneg (by linarith) hd.le,(div_le_one hd).mpr (by linarith)⟩
  have h₀ := P a (-a) ha ⟨by linarith,by linarith⟩ (by unfold a; field_simp; ring)
  have h₁ := P b (1-b) hb ⟨by linarith,by linarith⟩ (by unfold b; field_simp; ring)
  have h₂ : (1-x)^2/50 < (E-U)/4 := by
    have h := mul_lt_mul_of_pos_left h₀ (sq_pos_of_pos hd)
    unfold a at h
    convert h using 1
    · ring
    · field_simp
      ring
  have h₃ : (1-x)^2/50 < (1/2-x)^2*E + (1/2-x)*U/2 := by
    have h := mul_lt_mul_of_pos_left h₁ (sq_pos_of_pos hd)
    unfold b at h
    convert h using 1
    · ring
    · field_simp
      ring
  have h₄ : 2*(1-x)^2/50 < (1/2-x)*E := by
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [h₃,mul_lt_mul_of_pos_left h₂ (show 0 < 2*(1/2-x) by linarith)]
  linarith only [h₄]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

theorem StrictCE.degree_density (ce : StrictCE G w) (tf : TriangleFree G)
    (hw : Normalized w) (v : V) :
    let x := weightedDegree G w v
    (4/25)*(1-x)^2 < (1-2*x)*density G w := by
  have hh : restricted w Set.univ = w := by funext x; simp [restricted]
  have hu : setMass w Set.univ = 1 := by simpa [setMass] using hw.2
  have hp := Pair440.profile tf hw ce Set.univ v
  rw [hu,hh] at hp
  exact neighbour_pair (by linarith only [ce.degree_lt tf hw v]) hp

theorem StrictCE.degree_small (ce : StrictCE G w) (tf : TriangleFree G)
    (hw : Normalized w) (hr : density G w ≤ 1/5) (v : V) :
    weightedDegree G w v ≤ 8/25 := by
  have hp := ce.degree_density tf hw v
  dsimp only at hp
  have ht : 0 ≤ 1 - 2*weightedDegree G w v := by linarith only [ce.degree_lt tf hw v]
  linarith only [hp,mul_le_mul_of_nonneg_left hr ht,sq_nonneg (weightedDegree G w v-8/25)]

theorem StrictCE.degree_line (ce : StrictCE G w) (tf : TriangleFree G)
    (hw : Normalized w) (v : V) :
    weightedDegree G w v ≤ 32/125 + density G w/2 := by
  let x := weightedDegree G w v
  have hx : x < 2/5 := ce.degree_lt tf hw v
  have hp := ce.degree_density tf hw v
  dsimp only at hp
  have hb : 0 ≤ (2/5-x)*(42/25-104*x/25) := mul_nonneg (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < 1-2*x by linarith)
  unfold x at *
  linarith only [hb,hp]

end L128
#print axioms L128.StrictCE.degree_small
#print axioms L128.StrictCE.degree_line
