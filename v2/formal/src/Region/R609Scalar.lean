import Region.R609Cert

/-! R609, §§3–4. A single comparison at J handles the balanced endpoint as well.
All quantities are taken at the actual cut. -/
noncomputable section
namespace L128.R609

def M (y j : ℝ) := 3*(y-2/5) - 6*(y-10*j)*d y

theorem d_id {y : ℝ} (hy : 0 < y) : y * d y = y-1/2 := by
  unfold d
  field_simp
  ring

theorem M_pos {y j : ℝ} (hy : 1/2 ≤ y) (hj : 2/25*y^2 ≤ j) :
    0 < M y j := by
  have hp : 0 < y := by linarith
  have hd : 0 ≤ d y := div_nonneg (by linarith) hp.le
  have hm := mul_le_mul_of_nonneg_right hj hd
  have he := d_id hp
  have he' := congrArg (fun z : ℝ => y*z) he
  unfold M
  linarith only [hm, he, he', sq_nonneg (y-9/16)]

theorem short_data {y : ℝ} (hy : 1/2 ≤ y) (hu : y ≤ 11/20) :
    0 ≤ d y ∧ d y ≤ 1/11 ∧ 0 ≤ T y ∧ T y ≤ 1/5 ∧ -(1/5) ≤ A y := by
  have hp : 0 < y := by linarith
  have hd : 0 ≤ d y := div_nonneg (by linarith) hp.le
  have he : d y ≤ 1/11 := (div_le_iff₀ hp).mpr (by linarith)
  have ht : 0 ≤ T y := by unfold T; positivity
  have ht' : T y ≤ 1/5 := by
    unfold T
    nlinarith only [hd, he]
  refine ⟨hd,he,ht,ht',?_⟩
  unfold A
  linarith only [hy, mul_le_mul_of_nonneg_left ht' hp.le]

theorem short_J {y : ℝ} (hy : 1/2 ≤ y) (hu : y ≤ 11/20) :
    (1-T y)*J y = a₀ ∧ 0 < J y ∧ A y + 20*T y*J y < 0 ∧ L ≤ H y (J y) := by
  have hp : 0 < y := by linarith
  have ht : 0 < 1-T y := by linarith [(short_data hy hu).2.2.2.1]
  have hq : 0 < Q y := by
    rw [Q_eq hp] at ht
    simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < 4*y^2)).mp ht
  have hJ : (1-T y)*J y = a₀ := by
    rw [Q_eq hp]
    unfold J
    field_simp
    ring
  refine ⟨hJ, by unfold J a₀; positivity, ?_, ?_⟩
  · have h := E_neg hy hu
    rw [E_eq hp] at h
    have hh := neg_of_mul_neg_right h (by positivity : 0 ≤ 80*y^3)
    apply neg_of_mul_neg_right _ ht.le
    rw [← hJ] at hh
    linarith only [hh]
  · have h := N_nonneg hy hu
    rw [N_eq hp hq] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

theorem short_comparison {y j C u : ℝ} (hy : 1/2 ≤ y) (hu : y ≤ 11/20)
    (hj : 2/25*y^2 ≤ j) (hc : 2*j ≤ C)
    (hcost : u+j ≤ 2/47) (hhalf : 1/50 < u + d y*C + (d y)^2*j) :
    L ≤ H y j + M y j*(C-2*j) := by
  have hp : 0 < y := by linarith
  obtain ⟨hd,hd',ht,ht',ha⟩ := short_data hy hu
  obtain ⟨hJ,hJp,he,hN⟩ := short_J hy hu
  have hm := M_pos hy hj
  have hjp : 0 ≤ j := le_trans (by positivity) hj
  have hdel : 0 ≤ C - 2*j := by linarith
  have hcmp : 0 ≤ M y j*(C-2*j) := mul_nonneg hm.le hdel
  apply hN.trans
  rcases le_or_gt j (J y) with h|h
  · have h1 : A y + 10*T y*(j+J y) ≤ 0 := by
      linarith only [he,mul_le_mul_of_nonneg_left h ht]
    have h2 := mul_nonneg_of_nonpos_of_nonpos h1 (sub_nonpos.mpr h)
    unfold H
    linarith only [h2,hcmp]
  · have hh : (1-T y)*(j-J y) < d y*(C-2*j) := by
      rw [mul_sub, hJ]
      unfold a₀ T
      linarith only [hhalf,hcost]
    have h1 : 4/5*(j-J y) < 1/11*(C-2*j) := by
      linarith only [hh, mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr h.le),
        mul_le_mul_of_nonneg_right hd' hdel]
    have h2 : 3/20 ≤ M y j := by
      unfold M
      linarith only [hu,d_id hp,mul_nonneg hjp hd]
    have h3 := mul_le_mul_of_nonneg_right h2 hdel
    have h4 := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h.le)
    have h5 := mul_nonneg ht (sub_nonneg.mpr (pow_le_pow_left₀ hJp.le h.le 2))
    unfold H
    linarith only [h1,h3,h4,h5,h]

theorem middle_comparison {y : ℝ} (hl : 11/20 ≤ y) (hu : y ≤ 16/25)
    (j : ℝ) : L < H y j := by
  have hp : 0 < y := by linarith
  have hd : 0 < d y := div_pos (by linarith) hp
  have ht : 0 < T y := by unfold T; positivity
  have hz := Z_pos hl hu
  rw [Z_eq hp] at hz
  have h := pos_of_mul_pos_right hz (by positivity : 0 ≤ 200*y^2)
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ ht.le
  unfold H
  linarith only [h, sq_nonneg (A y + 20*T y*j)]

theorem lower {y j C u h : ℝ} (hy : 1/2 ≤ y) (hj : 2/25*y^2 < j) (hc : 2*j ≤ C)
    (hu : 0 ≤ u) (hcost : u+j ≤ 2/47) (hhalf : 1/50 < u + d y*C + (d y)^2*j)
    (hXX : 3*(y-2/5)*C + 6*(y-10*j)*u ≤ h) :
    L < h := by
  have hb : 0 < 6*(y-10*j) := by linarith
  have hr : H y j + M y j*(C-2*j) < h := by
    have hh := mul_lt_mul_of_pos_left hhalf hb
    unfold H A T M
    linarith only [hh, hXX]
  rcases le_or_gt y (11/20) with h₁|h₁
  · exact lt_of_le_of_lt (short_comparison hy h₁ hj.le hc hcost hhalf) hr
  rcases le_or_gt y (16/25) with h₂|h₂
  · have hcmp := mul_nonneg (M_pos hy hj.le).le (sub_nonneg.mpr hc)
    linarith only [hcmp, middle_comparison h₁.le h₂ j, hr]
  · have hC : 2*(2/25*(16/25)^2) < C := by
      nlinarith only [hj,hc,h₂]
    have hl := mul_le_mul_of_nonneg_right (show 3*(16/25-2/5) ≤ 3*(y-2/5) by
      linarith) (show 0 ≤ C by linarith)
    unfold L
    linarith only [hl,hC,hXX,mul_nonneg hb.le hu]

theorem above_R1 : (390625 : ℝ)/8544978 < L := by norm_num [L]

end L128.R609
