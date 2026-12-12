import Region.PrimaryScalar
import Region.CapDegree
import Region.CapCancel

/-! R2A, R685, PAID and the high-density floor. These four physical
inequalities do not use bipartisation or support minimality. -/
namespace L128
open Erdos128 Universal Primary
noncomputable section
set_option maxHeartbeats 600000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}

theorem MaxCut.profile (mc : MaxCut G w S) (tf : TriangleFree G)
    (hw : PositiveNormalized w) (hy : 1/2 ≤ setMass w S) (ce : StrictCE G w) :
    Profile (setMass w S) (density G w) (energy G (restricted w S))
      (energy G (restricted w Sᶜ)) (interaction G (restricted w Sᶜ) (restricted w S))
      (height G w S) := by
  have hw' := positiveNormalized_normalized hw
  obtain ⟨hj,hhalf⟩ := ce.profiles hw' hy
  have hk := mc.kappa hw tf ce
  exact ⟨hy,congrArg (fun z : ℝ => 2*z) (energy_partition G w S),hj.le,hhalf,
    mc.cross hw,energy_nonneg G (side_nonneg hw' _),hk,R609.XX mc hw tf ce hk⟩

theorem MaxCut.primary_budget (mc : MaxCut G w S) (tf : TriangleFree G)
    (hw : PositiveNormalized w) {D : ℝ} (hd : ∀ v, weightedDegree G w v ≤ D) :
    Budget (setMass w S) (energy G (restricted w S)) (energy G (restricted w Sᶜ))
      (interaction G (restricted w Sᶜ) (restricted w S)) (height G w S) D :=
  mc.cancel_bound hw tf hd (4/25*setMass w S)

theorem primary_floor (tf : TriangleFree G) (hw : PositiveNormalized w)
    (mc : MaxCut G w S) (hy : 1/2 ≤ setMass w S) (ce : StrictCE G w) :
    201/4000 < height G w S := by
  have hw' := positiveNormalized_normalized hw
  have hl : 7/40 ≤ density G w := by unfold density; linarith only [ce.raz_safe tf hw']
  exact (mc.profile tf hw hy ce).general hl
    (fun hr => mc.primary_budget tf hw (ce.degree_small tf hw' hr))
    (mc.primary_budget tf hw (fun v => (ce.degree_lt tf hw' v).le))

theorem high_floor (tf : TriangleFree G) (hw : PositiveNormalized w)
    (mc : MaxCut G w S) (hy : 1/2 ≤ setMass w S) (ce : StrictCE G w)
    (hr : 1243/5000 ≤ density G w) : 1377/25000 < height G w S := by
  have hw' := positiveNormalized_normalized hw
  exact (mc.profile tf hw hy ce).upper hr
    (mc.primary_budget tf hw (fun v => (ce.degree_lt tf hw' v).le))
    (mc.primary_budget tf hw (ce.degree_line tf hw'))

theorem paid_floor (tf : TriangleFree G) (hw : PositiveNormalized w)
    (mc : MaxCut G w S) (hy : 1/2 ≤ setMass w S) (ce : StrictCE G w) :
    4973/100000 + (interaction G (restricted w Sᶜ) (restricted w S) -
      2*energy G (restricted w S))/125 < height G w S := by
  have hr : density G w ≤ 1/2 := by
    unfold density
    linarith only [weighted_mantel_normalized G tf (positiveNormalized_normalized hw)]
  exact (mc.profile tf hw hy ce).paid hr (primary_floor tf hw mc hy ce)
    (high_floor tf hw mc hy ce)

theorem R2A (tf : TriangleFree G) (hw : PositiveNormalized w)
    (mc : MaxCut G w S) (hy : 1/2 ≤ setMass w S) (ce : StrictCE G w) :
    31/625 < height G w S ∧ 497/10000 < height G w S := by
  constructor <;> linarith only [primary_floor tf hw mc hy ce]

theorem low_height_halves (tf : TriangleFree G) (hw : PositiveNormalized w)
    (mc : MaxCut G w S) (hy : 1/2 ≤ setMass w S)
    (hh : height G w S ≤ 201/4000 ∨
      (1243/5000 ≤ density G w ∧ height G w S ≤ 1377/25000)) :
    HasHalfAtMost G w (1/50) := by
  by_contra hn
  have ce : StrictCE G w := fun f hf => lt_of_not_ge (fun he => hn ⟨f,hf,he⟩)
  rcases hh with ht|⟨hr,ht⟩
  · exact (primary_floor tf hw mc hy ce).not_ge ht
  · exact (high_floor tf hw mc hy ce hr).not_ge ht

end
end L128
#print axioms L128.primary_floor
#print axioms L128.R2A
#print axioms L128.paid_floor
#print axioms L128.high_floor
#print axioms L128.low_height_halves
