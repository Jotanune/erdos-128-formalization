import Universal.Filling

/-! S130–S159, common light-side identities. All energy inequalities are
on the same subweight. Its complement may overlap it on vertices. -/
namespace L128.Universal.Price
open Erdos128 Fill
noncomputable section
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w P H : V → ℝ}
variable {b y a d C : ℝ}

structure Split (w P H : V → ℝ) (y : ℝ) : Prop where
  bought : Subweight w P
  rest : Subweight w H
  part : ∀ v, P v + H v = w v
  mass : ∑ v, P v = (1-y)/2
  other : ∑ v, H v = (1+y)/2

theorem complement (hw : Normalized w) (hp : Subweight w P)
    (hm : ∑ v, P v = (1-y)/2) : Split w P (fun v => w v-P v) y := by
  refine ⟨hp,fun v => ⟨sub_nonneg.mpr (hp v).2,sub_le_self _ (hp v).1⟩,
    fun v => by ring,hm,?_⟩
  rw [Finset.sum_sub_distrib,hw.2,hm]
  ring

theorem Split.total (h : Split w P H y) (G : SimpleGraph V) :
    density G w = 2*(energy G P + interaction G P H + energy G H) := by
  have he : (fun v => P v + 1*H v) = w := by funext v; simpa using h.part v
  unfold density
  rw [← he,energy_affine]
  ring

theorem Split.pay (h : Split w P H y) (ce : NoCheapHalf G w b)
    (model : Model G H (y/2) d C) : b ≤ energy G P + d*interaction G P H + C := by
  obtain ⟨I,fi,π,F,hπ,hf,havg,hcost⟩ := model
  have hh (i : I) : PhysicalHalf w (fun v => P v + 1*F i v) := by
    simp only [one_mul]
    constructor
    · intro v
      exact ⟨add_nonneg (h.bought v).1 ((hf i).1 v).1,
        (add_le_add_left ((hf i).1 v).2 _).trans_eq (h.part v)⟩
    · rw [Finset.sum_add_distrib,(hf i).2,h.mass]
      ring
  have hl := mean_mono hπ.1 (fun i => ce _ (hh i))
  have hi : lawMean π (fun i => interaction G P (F i)) = d*interaction G P H := by
    rw [mean_interaction]
    simp only [havg,interaction_scale]
  simp only [energy_affine,lawMean_add,lawMean_smul,lawMean_const hπ,hi] at hl
  simp only [one_pow,one_mul] at hl
  linarith only [hl,hcost]

theorem Split.proportional_model (h : Split w P H y) (hy : 0 ≤ y) (G : SimpleGraph V) :
    Model G H (y/2) (y/(1+y)) ((y/(1+y))^2*energy G H) := by
  apply Model.deterministic _ le_rfl
  have hp : 0 < 1+y := by linarith
  refine ⟨fun v => ⟨mul_nonneg (div_nonneg hy hp.le) (h.rest v).1,
    mul_le_of_le_one_left (h.rest v).1 ((div_le_one hp).mpr (by linarith))⟩,?_⟩
  rw [← Finset.mul_sum,h.other]
  field_simp

theorem Split.upper (h : Split w P H y) (ce : NoCheapHalf G w b) (hy : 0 ≤ y)
    (model : Model G H (y/2) (y/(1+y)) C) :
    2*b*(1+y) - y*density G w + y*(2*energy G H) - 2*(1+y)*C ≤ 2*energy G P := by
  have hp : 0 < 1+y := by linarith
  have he := h.pay ce model
  have ht := mul_le_mul_of_nonneg_left he hp.le
  have hu : (1+y)*(y/(1+y))*interaction G P H = y*interaction G P H := by field_simp
  rw [h.total G]
  linarith only [ht,hu]

theorem Split.light_proportional (h : Split w P H y) (ce : NoCheapHalf G w b) (hy : 0 ≤ y) :
    2*b*(1+y) - y*density G w + (y/(1+y))*(2*energy G H) ≤ 2*energy G P := by
  have ht := h.upper ce hy (h.proportional_model hy G)
  have hp : 0 < 1+y := by linarith
  have he : y*(2*energy G H) - 2*(1+y)*((y/(1+y))^2*energy G H) =
      (y/(1+y))*(2*energy G H) := by
    field_simp
    ring
  linarith only [ht,he]

theorem Split.light_basic (h : Split w P H y) (ce : NoCheapHalf G w b) (hy : 0 ≤ y) :
    2*b*(1+y)^2 - y*density G w ≤ 2*energy G P := by
  have hp : 0 < 1+y := by linarith
  have hb : 2*b*(1+y)^2 ≤ 2*energy G H := by
    linarith only [proportional ce h.rest h.other (by linarith)]
  have he : y/(1+y)*(2*b*(1+y)^2) = 2*b*y*(1+y) := by field_simp; ring
  linarith only [h.light_proportional ce hy,
    mul_le_mul_of_nonneg_left hb (div_nonneg hy hp.le),he]

theorem Split.light_cubic (h : Split w P H y) (ce : NoCheapHalf G w b) (hy : 0 ≤ y)
    (model : Model G H (y/2) (y/(1+y)) (C*y^3/(2*(1+y)))) :
    2*b*(1+y) - y*density G w + y*(2*energy G H) - C*y^3 ≤ 2*energy G P := by
  have hp : 0 < 1+y := by linarith
  have he : 2*(1+y)*(C*y^3/(2*(1+y))) = C*y^3 := by field_simp
  linarith only [h.upper ce hy model,he]

theorem Split.s60 (h : Split w P H y) (tf : TriangleFree G) (hy : 0 ≤ y) :
    Model G H (y/2) (y/(1+y)) ((3/16)*y^3/(2*(1+y))) := by
  have hp : 0 < 1+y := by linarith
  have m := filling tf (fun v => (h.rest v).1) h.other (by linarith) (a:=y/2)
    (by linarith) (by linarith)
  rw [show (y/2)/((1+y)/2) = y/(1+y) by field_simp,
      show 3*(y/2)^3/(8*((1+y)/2)) = (3/16)*y^3/(2*(1+y)) by field_simp; ring] at m
  exact m

theorem Split.light_fill (h : Split w P H y) (tf : TriangleFree G)
    (ce : NoCheapHalf G w b) (hy : 0 ≤ y) :
    2*b*(1+y) - y*density G w + y*(2*energy G H) - 3/16*y^3 ≤ 2*energy G P :=
  h.light_cubic ce hy (h.s60 tf hy)

end
end L128.Universal.Price
#print axioms L128.Universal.Price.Split.light_basic
#print axioms L128.Universal.Price.Split.light_fill
