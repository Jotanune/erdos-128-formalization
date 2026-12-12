import Region.Cut

/-! PAIR440. One independent neighbour set, two physical fractions and
a single U, eliminated with nonnegative multipliers. -/
noncomputable section
open scoped Classical
open Erdos128
namespace L128.Pair440
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}

theorem profile (tf : TriangleFree G) (hw : Normalized w) (ce : StrictCE G w)
    (S : Set V) (r : V) (s k : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) (hk : 0 ≤ s+k ∧ s+k ≤ 1)
    (hm : s * setMass w S + k * weightedDegree G (restricted w S) r = 1/2) :
    1/50 < s^2*energy G (restricted w S) + s*k*neighborSecondDegree G (restricted w S) r := by
  let Y := restricted w S
  let N := neighborSites G r
  let A := restricted Y N
  let f := fun v => s * Y v + k * A v
  have hf : PhysicalHalf w f := by
    constructor
    · intro v
      have hy : 0 ≤ Y v := side_nonneg hw _ v
      have hl : Y v ≤ w v := by
        by_cases hv : v ∈ S
        · simp [Y,restricted,hv]
        · simpa [Y,restricted,hv] using hw.1 v
      by_cases hv : v ∈ N
      · change 0 ≤ s * Y v + k * A v ∧ s * Y v + k * A v ≤ _
        rw [show A v = Y v by simp [A,restricted,hv],← add_mul]
        exact ⟨mul_nonneg hk.1 hy, (mul_le_of_le_one_left hy hk.2).trans hl⟩
      · change 0 ≤ s * Y v + k * A v ∧ s * Y v + k * A v ≤ _
        rw [show A v = 0 by simp [A,restricted,hv],mul_zero,add_zero]
        exact ⟨mul_nonneg hs.1 hy, (mul_le_of_le_one_left hy hs.2).trans hl⟩
    · unfold f
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact hm
  have he : energy G A = 0 :=
    energy_restricted_independent G Y N (neighborhood_independent G tf r)
  have hc : interaction G (fun v => s*Y v) A = s*neighborSecondDegree G Y r := by
    rw [completion_interaction_comm,interaction_eq_degree_sum,← interaction_neighborhood,
      completion_interaction_comm G Y,interaction_eq_degree_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => mul_assoc _ _ _
  have hx := ce f hf
  unfold f at hx
  rw [energy_affine G (fun v => s*Y v) A k,energy_scale,hc,he] at hx
  change 1/50 < s^2*energy G Y + s*k*neighborSecondDegree G Y r
  linarith only [hx]

theorem cancel {y a j U : ℝ} (hy : 1/2 ≤ y) (ha : 0 < a) (hu : a < 1/2)
    (hq : y-1/2 ≤ a)
    (P : ∀ s k : ℝ, (0 ≤ s ∧ s ≤ 1) → (0 ≤ s+k ∧ s+k ≤ 1) →
      s*y+k*a = 1/2 → 1/50 < s^2*j + s*k*U) :
    0 < j/4-y^2/50-a*(j/2+(1/2-2*y)/50) := by
  have ht : 0 < y-a := by linarith
  have hq₀ : 0 ≤ (y-1/2)/a := div_nonneg (by linarith) ha.le
  have hq₁ : (y-1/2)/a ≤ 1 := (div_le_one ha).mpr hq
  have hs₀ : 0 ≤ (1/2-a)/(y-a) := div_nonneg (by linarith) ht.le
  have hs₁ : (1/2-a)/(y-a) ≤ 1 := (div_le_one ht).mpr (by linarith)
  have e := P 1 (-((y-1/2)/a)) (by norm_num) ⟨by linarith, by linarith⟩
    (by field_simp; ring)
  have f := P ((1/2-a)/(y-a)) (1-(1/2-a)/(y-a)) ⟨hs₀,hs₁⟩ ⟨by linarith,by linarith⟩
    (by field_simp; ring)
  have e' := mul_lt_mul_of_pos_left e ha
  have f' := mul_lt_mul_of_pos_left f (sq_pos_of_pos ht)
  have he : 0 < a*(j-1/50)-(y-1/2)*U := by
    apply sub_pos.mpr at e'
    convert e' using 1
    field_simp
    ring
  have hf : 0 < j*(1/2-a)^2+(y-1/2)*(1/2-a)*U-(y-a)^2/50 := by
    apply sub_pos.mpr at f'
    convert f' using 1
    field_simp
    ring
  linarith only [hf,mul_pos (sub_pos.mpr hu) he]

def poly (x j : ℝ) := -j^2+(6+17*x)*j/100-x*(1-x)^2/50

theorem poly_pos_scalar {x y j a : ℝ} (hx : 0 < x) (hxy : x+y=1)
    (hj : 2/25*y^2 < j) (ha : 2*j ≤ x*a)
    (h : 0 < j/4-y^2/50-a*(j/2+(1/2-2*y)/50)) : 0 < poly x j := by
  have hd : 0 < j/2+(1/2-2*y)/50 := by
    linarith only [hj,sq_nonneg (y-1/2)]
  have he : y = 1-x := by linarith
  subst y
  unfold poly
  linarith only [mul_pos hx h, mul_le_mul_of_nonneg_right ha hd.le]

theorem poly_pos (tf : TriangleFree G) (hw : PositiveNormalized w) (ce : StrictCE G w)
    (mc : MaxCut G w S) (hy : 1/2 ≤ setMass w S) :
    0 < poly (setMass w Sᶜ) (energy G (restricted w S)) := by
  let X := restricted w Sᶜ
  let Y := restricted w S
  let x := setMass w Sᶜ
  let y := setMass w S
  let j := energy G Y
  let a := weightedDegree G Y
  have hw' := positiveNormalized_normalized hw
  have hxy : x+y = 1 := by unfold x y; rw [setMass_complement hw']; ring
  have hj : 2/25*y^2 < j := (ce.profiles hw' hy).1
  have hjp : 0 < j := lt_of_le_of_lt (by positivity) hj
  have hn : Finset.univ.Nonempty (α := V) := by
    by_contra ht
    have hu := Finset.not_nonempty_iff_eq_empty.mp ht
    have h := hw.2
    rw [hu, Finset.sum_empty] at h
    norm_num at h
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image (Finset.univ : Finset V) a hn
  have ha : 2*j ≤ x * a r := by
    apply (mc.cross hw).trans
    rw [completion_interaction_comm, interaction_eq_degree_sum]
    change (∑ v, X v*a v) ≤ (∑ v, X v)*a r
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hr v hv) (side_nonneg hw' _ _)
  have hx₀ : 0 ≤ x := Finset.sum_nonneg fun v _ => side_nonneg hw' Sᶜ v
  have hx : 0 < x := by
    by_contra! h
    rw [le_antisymm h hx₀,zero_mul] at ha
    linarith
  have hv : 0 < a r := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith : 0 < 2*j) ha) hx.le
  have hu : a r < 1/2 := by
    have hb := sides_degree G w S r
    change weightedDegree G (restricted w S) r < _
    linarith only [hb,ce.degree_lt tf hw' r,side_degree_nonneg G hw' Sᶜ r]
  have hq : y-1/2 ≤ a r := by
    apply le_of_mul_le_mul_left _ hx
    have hy' : y = 1-x := by linarith
    rw [hy'] at hj ⊢
    linarith only [ha,hj,sq_nonneg (116*x-41)]
  exact poly_pos_scalar hx hxy hj ha (cancel hy hv hu hq (profile tf hw' ce S r))

end L128.Pair440
