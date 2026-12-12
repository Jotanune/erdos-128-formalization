import Universal.Density

/-! S130, S136 §2. An arbitrary subweight, with overlapping supports
permitted. The two pure profiles already proved in Erdos128.OriginalDomain
suffice, after renormalising the subweight instead of restricting to a set. -/
namespace L128.Universal
open Erdos128
noncomputable section

def loss (y : ℝ) : ℝ := min (y^2) (1/25)

/-- The guard is used in the region where the deletion gain would fail. -/
theorem deletion_guard {m k : ℝ} (hm : 23/250 ≤ m) (hk : m*(24/25) ≤ k) :
    pureGuard m k < 0 := by
  have hm' : 0 < m := by linarith
  apply lt_of_le_of_lt (pureGuard_antitone_k m _ k (by positivity) hk)
  have hd : 0 < 1 + m*(24/25) := by positivity
  have h : 0 < 96*m^2 + 3*m - 1 := by nlinarith
  unfold pureGuard
  have he : ((m - m*(24/25)) + (m*(24/25)+m)^2/(1+m*(24/25)) - 4*m^2) *
      (1+m*(24/25)) = -(m/25)*(96*m^2+3*m-1) := by
    field_simp
    ring
  exact neg_of_mul_neg_left (he.trans_lt (mul_neg_of_neg_of_pos (by linarith) h)) hd.le

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w H : V → ℝ} {M b y : ℝ}

def Subweight (w H : V → ℝ) : Prop := ∀ v, 0 ≤ H v ∧ H v ≤ w v

def unit (H : V → ℝ) (M : ℝ) := fun v => (1/M)*H v

theorem unit_normalized (hH : ∀ v, 0 ≤ H v) (hm : ∑ v, H v = M) (hp : 0 < M) :
    Normalized (unit H M) := by
  constructor
  · intro v
    exact mul_nonneg (by positivity) (hH v)
  · unfold unit
    rw [← Finset.mul_sum, hm, div_mul_cancel₀ _ hp.ne']

omit [Fintype V] in
theorem recover (H : V → ℝ) (hp : 0 < M) (v : V) : M * unit H M v = H v := by
  unfold unit
  field_simp

theorem unit_energy (G : SimpleGraph V) (H : V → ℝ) (hp : 0 < M) :
    M^2 * energy G (unit H M) = energy G H := by
  rw [← energy_scale]
  simp only [recover H hp]

theorem portion (ce : NoCheapHalf G w b) (hH : Subweight w H) (hp : 0 < M) :
    PortionLowerBound G (unit H M) (1/(2*M)) (4*b) := by
  intro f hf
  have hp' : PhysicalHalf w (fun v => M*f v) := by
    constructor
    · intro v
      refine ⟨mul_nonneg hp.le (hf.1 v).1, ?_⟩
      exact (mul_le_mul_of_nonneg_left (hf.1 v).2 hp.le).trans
        ((recover H hp v).le.trans (hH v).2)
    · rw [← Finset.mul_sum,hf.2]
      field_simp
      ring
  have he := ce _ hp'
  rw [energy_scale] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  calc
    M^2 * (4*b*(1/(2*M))^2) = b := by field_simp; ring
    _ ≤ _ := he

theorem proportional (ce : NoCheapHalf G w b) (hH : Subweight w H)
    (hm : ∑ v, H v = M) (hp : 1/2 ≤ M) :
    4*b*M^2 ≤ energy G H := by
  have h : 0 < M := by linarith
  have hf : PhysicalHalf w (fun v => 1/(2*M)*H v) := by
    have hu : 1/(2*M) ≤ 1 := (div_le_one (by positivity : 0 < 2*M)).mpr (by linarith)
    constructor
    · intro v
      exact ⟨mul_nonneg (by positivity) (hH v).1,
        (mul_le_of_le_one_left (hH v).1 hu).trans (hH v).2⟩
    · rw [← Finset.mul_sum,hm]
      field_simp
      ring
  have he := ce _ hf
  rw [energy_scale] at he
  rw [div_pow,one_pow,one_div,inv_mul_eq_div] at he
  have he' := (le_div_iff₀ (by positivity : 0 < (2*M)^2)).mp he
  linarith only [he']

/-- Inequality (2) in multiplicative form, also at y = 0. -/
theorem deletion (tf : TriangleFree G) (ce : NoCheapHalf G w b) (hb : 23/1000 ≤ b)
    (hH : Subweight w H) (hm : ∑ v, H v = (1+y)/2) (hy : 0 ≤ y) :
    b*(1+y)^2 ≤ energy G H * (1-loss y) := by
  let M := (1+y)/2
  have hu : 1/2 ≤ M := by unfold M; linarith
  have hp : 0 < M := by linarith
  have he : 4*b*M^2 ≤ energy G H := proportional ce hH hm hu
  rcases hy.eq_or_lt with h|h
  · subst y
    norm_num [loss,M] at *
    linarith only [he]
  have hE := unit_energy G H hp
  have hm₀ : 4*b ≤ energy G (unit H M) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rw [hE,mul_comm]
    exact he
  by_contra! hbad
  have hg : energy G (unit H M) * (24/25) ≤ 4*b := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rw [← mul_assoc,hE]
    have hn := energy_nonneg G (fun v => (hH v).1)
    have ht := mul_le_mul_of_nonneg_left (show 24/25 ≤ 1-loss y by
      unfold loss; linarith only [min_le_right (y^2) (1/25:ℝ)]) hn
    dsimp [M]
    linarith only [ht,hbad]
  have hs := pure_guard_sigma G tf
    (unit_normalized (fun v => (hH v).1) hm hp)
    (1/(2*M)) (4*b) (by positivity)
    ((div_lt_one (by positivity : 0 < 2*M)).mpr (by unfold M; linarith))
    (by linarith) (portion ce hH hp) hm₀ (deletion_guard (by linarith) hg)
  have hr : b*M ≤ energy G H*(1-M) := by
    apply pure_sigma_energy_relation _ _ _ (by unfold M; linarith)
    rwa [← hE,mul_div_cancel_left₀ _ (sq_pos_of_pos hp).ne']
  have ht := mul_le_mul_of_nonneg_right hr (show 0 ≤ 4*M by positivity)
  have hn := energy_nonneg G (fun v => (hH v).1)
  have hl := mul_le_mul_of_nonneg_left (show 1-y^2 ≤ 1-loss y by
    unfold loss; linarith only [min_le_left (y^2) (1/25:ℝ)]) hn
  dsimp [M] at ht
  linarith only [ht,hl,hbad]

end
end L128.Universal
#print axioms L128.Universal.deletion
