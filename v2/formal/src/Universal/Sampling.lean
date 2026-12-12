import Universal.Centered
import Mathlib.Data.Fintype.Option

/-! A finite law of feasible subweights, with exact componentwise
expectation and a bound on mean energy. Every atom has the required quota. -/
namespace L128.Universal.Fill
open Erdos128
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {μ H : V → ℝ}
    {a M d C D : ℝ}

def Model (G : SimpleGraph V) (H : V → ℝ) (a d C : ℝ) : Prop :=
  ∃ (I : Type u) (_ : Fintype I) (π : I → ℝ) (F : I → V → ℝ),
    Normalized π ∧ (∀ i, PhysicalPortion H a (F i)) ∧
    (∀ v, lawMean π (fun i => F i v) = d * H v) ∧ lawMean π (fun i => energy G (F i)) ≤ C

theorem Model.weaken (h : Model G H a d C) (hcd : C ≤ D) : Model G H a d D := by
  obtain ⟨I,fi,π,F,hπ,hf,hm,he⟩ := h
  exact ⟨I,fi,π,F,hπ,hf,hm,he.trans hcd⟩

theorem Model.deterministic (h : PhysicalPortion H a (fun v => d*H v))
    (he : d^2 * energy G H ≤ C) : Model G H a d C := by
  let π := fun _ : PUnit.{u+1} => (1:ℝ)
  have hn : Normalized π := by simp [Normalized,π]
  refine ⟨PUnit, inferInstance,π,fun _ v => d*H v,hn,fun _ => h,?_,?_⟩
  · intro v
    exact lawMean_const hn _
  · rw [lawMean_const hn,energy_scale]
    exact he

theorem Model.zero (G : SimpleGraph V) (hn : ∀ v, 0 ≤ H v) : Model G H 0 0 0 := by
  apply Model.deterministic
  · simp [PhysicalPortion,hn]
  · norm_num

theorem Model.scale (h : Model G μ a d C) (hp : 0 ≤ M) :
    Model G (fun v => M*μ v) (M*a) d (M^2*C) := by
  obtain ⟨I,fi,π,F,hπ,hf,hm,he⟩ := h
  refine ⟨I,fi,π,fun i v => M*F i v,hπ,?_,?_,?_⟩
  · intro i
    refine ⟨fun v => ⟨mul_nonneg hp ((hf i).1 v).1,
      mul_le_mul_of_nonneg_left ((hf i).1 v).2 hp⟩,?_⟩
    rw [← Finset.mul_sum,(hf i).2]
  · intro v
    rw [lawMean_smul,hm]
    ring
  · simp only [energy_scale,lawMean_smul]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem affine_range {x w s t : ℝ} (hx : 0 ≤ x) (hw : x ≤ w)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ s+t) (ht' : s+t ≤ 1) :
    0 ≤ s*w + t*x ∧ s*w + t*x ≤ w := by
  constructor
  · linarith only [mul_nonneg hs (sub_nonneg.mpr hw),mul_nonneg ht hx]
  · linarith only [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hw),
      mul_nonneg (sub_nonneg.mpr ht') hx]

theorem Model.affine (h : Model G μ d d C) (hμ : Normalized μ)
    (s t : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ s+t) (ht' : s+t ≤ 1) :
    Model G μ (s+t*d) (s+t*d) ((s^2+2*s*t*d)*energy G μ + t^2*C) := by
  obtain ⟨I,fi,π,F,hπ,hf,hm,he⟩ := h
  refine ⟨I,fi,π,fun i v => s*μ v + t*F i v,hπ,?_,?_,?_⟩
  · intro i
    refine ⟨fun v => affine_range ((hf i).1 v).1 ((hf i).1 v).2 hs hs' ht ht',?_⟩
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hμ.2,(hf i).2,mul_one]
  · intro v
    rw [lawMean_add,lawMean_const hπ,lawMean_smul,hm]
    ring
  · have hi : lawMean π (fun i => interaction G (fun v => s*μ v) (F i)) =
        d*(s*(2*energy G μ)) := by
      rw [mean_interaction]
      simp only [hm,interaction_scale]
      rw [interaction_symm,interaction_scale,interaction_self]
    simp only [energy_affine,lawMean_add,lawMean_const hπ,lawMean_smul,hi,energy_scale]
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg t)]

/-- Reinsert one independent piece removed from the capacity.
The scaled cost of the remainder cancels the mixture probability. -/
theorem insert_piece (P : V → ℝ) (ha : 0 < a) (hm : a < M)
    (hp : PhysicalPortion H a P) (he : energy G P = 0)
    (hr : Model G (fun v => H v-P v) a (a/(M-a)) (3*a^3/(8*(M-a)))) :
    Model G H a (a/M) (3*a^3/(8*M)) := by
  obtain ⟨I,fi,π,F,hπ,hf,havg,hcost⟩ := hr
  have ho : 0 < M := ha.trans hm
  have hd := sub_pos.mpr hm
  let σ : Option I → ℝ := fun i => Option.elim i (a/M) (fun j => (M-a)/M * π j)
  let A : Option I → V → ℝ := fun i => Option.elim i P F
  have hσ : Normalized σ := by
    constructor
    · intro i
      cases i with
      | none => exact div_nonneg ha.le ho.le
      | some j => exact mul_nonneg (div_nonneg hd.le ho.le) (hπ.1 j)
    · rw [Fintype.sum_option]
      change a/M + ∑ j, (M-a)/M * π j = 1
      rw [← Finset.mul_sum,hπ.2]
      field_simp
      <;> ring
  have mean (g : (V → ℝ) → ℝ) :
      lawMean σ (fun i => g (A i)) =
        a/M * g P + (M-a)/M * lawMean π (fun j => g (F j)) := by
    unfold lawMean
    rw [Fintype.sum_option,Finset.mul_sum]
    simp only [σ,A,Option.elim,mul_assoc]
  refine ⟨Option I,inferInstance,σ,A,hσ,?_,?_,?_⟩
  · intro j
    cases j with
    | none => exact hp
    | some i =>
      refine ⟨fun v => ⟨((hf i).1 v).1,?_⟩,(hf i).2⟩
      exact ((hf i).1 v).2.trans (sub_le_self _ ((hp.1 v).1))
  · intro v
    have hu := mean (fun g => g v)
    rw [hu,havg]
    field_simp
    <;> ring
  · rw [mean (energy G),he,mul_zero,zero_add]
    apply (mul_le_mul_of_nonneg_left hcost (div_nonneg hd.le ho.le)).trans
    apply le_of_eq
    field_simp
    <;> ring

end
end L128.Universal.Fill
#print axioms L128.Universal.Fill.insert_piece
