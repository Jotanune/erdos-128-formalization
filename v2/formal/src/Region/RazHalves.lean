import Region.RazScalar

/-! Payment of a fixed holding H followed by a uniform fraction of a
reserve R. The denominator is positive and the inequalities are strict. -/
namespace L128.Raz
open Erdos128 Universal.Fill
noncomputable section
set_option maxHeartbeats 800000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w A B H R : V → ℝ} {x y d a : ℝ}

theorem uniform_bill (ce : StrictCE G w)
    (hH : ∀ v, 0 ≤ H v) (hR : ∀ v, 0 ≤ R v)
    (hc : ∀ v, H v + R v ≤ w v)
    (hA : ∑ v, H v = a) (hr : ∑ v, R v = d)
    (hd : 0 < d) (ha : a ≤ 1/2) (hf : 1/2-a ≤ d) :
    d^2/50 < d^2*energy G H + (1/2-a)*d*interaction G H R + (1/2-a)^2*energy G R := by
  let s := (1/2-a)/d
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr ha) hd.le
  have hu : s ≤ 1 := (div_le_one hd).mpr hf
  have hp : PhysicalHalf w (fun v => H v + s*R v) := by
    constructor
    · intro v
      exact ⟨add_nonneg (hH v) (mul_nonneg hs (hR v)),
        (add_le_add_left (mul_le_of_le_one_left (hR v) hu) _).trans (hc v)⟩
    · rw [Finset.sum_add_distrib,← Finset.mul_sum,hA,hr]
      unfold s
      rw [div_mul_cancel₀ _ hd.ne']
      ring
  have h := ce _ hp
  rw [energy_affine] at h
  have ht := mul_lt_mul_of_pos_left h (sq_pos_of_pos hd)
  convert ht using 1
  · ring
  · unfold s
    field_simp
    ring

theorem joined_energy (G : SimpleGraph V) (A B : V → ℝ)
    (ha : energy G A = 0) (hb : energy G B = 0) :
    energy G (fun v => A v+B v) = interaction G A B := by
  simpa only [one_mul,one_pow,ha,hb,zero_add,add_zero] using energy_affine G A B 1

theorem joined_interaction (G : SimpleGraph V) (A B R : V → ℝ) :
    interaction G (fun v => A v+B v) R = interaction G A R + interaction G B R := by
  rw [interaction_symm,interaction_symm G A,interaction_symm G B]
  simpa only [one_mul] using interaction_shift G R A B 1

structure Parts (G : SimpleGraph V) (w A B R : V → ℝ) (x y : ℝ) : Prop where
  left : ∀ v, 0 ≤ A v
  right : ∀ v, 0 ≤ B v
  rest : ∀ v, 0 ≤ R v
  whole : ∀ v, A v + B v + R v = w v
  smallLeft : x ≤ 1/4
  smallRight : y ≤ 1/4
  massLeft : ∑ v, A v = x
  massRight : ∑ v, B v = y
  massRest : ∑ v, R v = 1-x-y
  indepLeft : energy G A = 0
  indepRight : energy G B = 0

namespace Parts

theorem swap (p : Parts G w A B R x y) : Parts G w B A R y x :=
  ⟨p.right,p.left,p.rest,fun v => by rw [add_comm (B v),p.whole],p.smallRight,
    p.smallLeft,p.massRight,p.massLeft,by linarith only [p.massRest],p.indepRight,p.indepLeft⟩

theorem union_half (p : Parts G w A B R x y) (ce : StrictCE G w) :
    0 < pay0 x y (interaction G A B) (interaction G A R) (interaction G B R) (energy G R) := by
  have hh : ∑ v, (A v+B v) = x+y := by rw [Finset.sum_add_distrib,p.massLeft,p.massRight]
  have h := uniform_bill ce (H := fun v => A v+B v) (fun v => add_nonneg (p.left v) (p.right v))
    p.rest (fun v => (p.whole v).le) hh p.massRest
    (by linarith only [p.smallLeft,p.smallRight]) (by linarith only [p.smallLeft,p.smallRight])
    (by linarith)
  rw [joined_energy G A B p.indepLeft p.indepRight,joined_interaction] at h
  unfold pay0
  linarith only [h]

theorem left_half (p : Parts G w A B R x y) (ce : StrictCE G w) :
    0 < pay1 x y (interaction G A R) (energy G R) := by
  have h := uniform_bill ce p.left p.rest (fun v => by linarith only [p.whole v,p.right v])
    p.massLeft p.massRest (by linarith only [p.smallLeft,p.smallRight])
    (by linarith only [p.smallLeft]) (by linarith only [p.smallRight])
  rw [p.indepLeft] at h
  unfold pay1
  linarith only [h]

theorem total (p : Parts G w A B R x y) :
    energy G w = interaction G A B + interaction G A R + interaction G B R + energy G R := by
  have he := energy_affine G (fun v => A v+B v) R 1
  rw [joined_energy G A B p.indepLeft p.indepRight,joined_interaction] at he
  simp only [one_mul,one_pow,p.whole] at he
  linarith only [he]

theorem incident (p : Parts G w A B R x y) :
    interaction G A B + interaction G A R = interaction G A w := by
  have he := joined_interaction G (fun v => A v+B v) R A
  rw [joined_interaction G A B A,interaction_self,p.indepLeft,interaction_symm G B A,interaction_symm G R A] at he
  simp only [p.whole] at he
  rw [interaction_symm G A w]
  linarith only [he]

end Parts
end
end L128.Raz
#print axioms L128.Raz.Parts.union_half
#print axioms L128.Raz.Parts.left_half
