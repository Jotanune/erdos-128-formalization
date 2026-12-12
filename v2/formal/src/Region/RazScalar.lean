import Region.RazPolynomial

/-! Exact cancellation of the halves in the two degree branches. -/
namespace L128.Raz
noncomputable section
set_option maxHeartbeats 1600000

theorem large_degree {x E U : ℝ} (hx : 1/4 ≤ x) (hu : x < 1/2)
    (P : ∀ s k : ℝ, (0 ≤ s ∧ s ≤ 1) → (0 ≤ s+k ∧ s+k ≤ 1) →
      s*1+k*x = 1/2 → 1/50 < s^2*E + s*k*U) :
    9/50 < 2*E := by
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
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hu.le)
  linarith only [h₄,hx,sq_nonneg (x-1/4)]

def pay0 (x y C U V W : ℝ) :=
  (1-x-y)^2*C + (1/2-x-y)*(1-x-y)*(U+V) + (1/2-x-y)^2*W - (1-x-y)^2/50

def pay1 (x y U W : ℝ) :=
  (1/2-x)*(1-x-y)*U + (1/2-x)^2*W - (1-x-y)^2/50

theorem combine (x y C U V W : ℝ) :
    100 * ((1-2*x)*(1-2*y)*pay0 x y C U V W +
      (1-2*y)*pay1 x y U W + 2*y*pay1 y x V W)
    + (1-x-y) * (Q (2*(C+U+V+W)) x y +
        50*(1-2*y)*(1-2*x-2*y)*(x*y-(C+U))) = 0 := by
  unfold pay0 pay1 Q
  ring

theorem small_degree {x y C U V W E : ℝ}
    (hd : 4/25 ≤ 2*E) (hu : 2*E ≤ x) (hx : x ≤ 1/4)
    (hy : 0 ≤ y) (hyx : y ≤ x) (he : E = C+U+V+W)
    (hb : C+U ≤ x*y) (h₀ : 0 < pay0 x y C U V W)
    (h₁ : 0 < pay1 x y U W) (h₂ : 0 < pay1 y x V W) :
    threshold < 2*E := by
  by_contra! h
  have hq := positive_Q hd hu hx hy hyx h
  rw [he] at hq
  have hp : 0 < 1-2*x := by linarith
  have hv : 0 < 1-2*y := by linarith
  have hc : 0 ≤ 1-2*x-2*y := by linarith
  have hi : 0 ≤ (1-x-y)*(Q (2*(C+U+V+W)) x y +
      50*(1-2*y)*(1-2*x-2*y)*(x*y-(C+U))) :=
    mul_nonneg (by linarith) (add_nonneg hq
      (mul_nonneg (by positivity) (sub_nonneg.mpr hb)))
  linarith only [hi,combine x y C U V W,
    mul_pos (mul_pos hp hv) h₀,mul_pos hv h₁,
    mul_nonneg (show 0 ≤ 2*y by positivity) h₂.le]

end
end L128.Raz
#print axioms L128.Raz.large_degree
#print axioms L128.Raz.small_degree
