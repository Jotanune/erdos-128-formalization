import Region.Cut
import Universal.Moments

/-! E475. A fractional cut at the two independent neighbourhoods is
rounded by the existing multiaffine proof. This uses no bipartisation
theorem and applies even to two overlapping independent sets. -/
namespace L128
open Erdos128 Universal Universal.Fill
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}

def surplus (G : SimpleGraph V) (w : V → ℝ) (S : Set V) :=
  energy G w - 2*vertexCutCost G w S

theorem surplus_eq (G : SimpleGraph V) (w : V → ℝ) (S : Set V) :
    surplus G w S = interaction G (restricted w Sᶜ) (restricted w S) -
      energy G (restricted w Sᶜ) - energy G (restricted w S) := by
  unfold surplus vertexCutCost
  linarith only [energy_partition G w S]

theorem MaxCut.field (mc : MaxCut G w S) (f : V → ℝ)
    (h : ∀ v, -w v ≤ f v ∧ f v ≤ w v) : -energy G f ≤ surplus G w S := by
  let z := fun v => (1/2:ℝ)*(w v+1*f v)
  have hz : ∀ v, 0 ≤ z v ∧ z v ≤ w v := by
    intro v
    unfold z
    constructor <;> linarith only [(h v).1,(h v).2]
  obtain ⟨T,ht⟩ := fractionalCutCost_round_to_cut G w z hz
  have he : vertexCutCost G w S ≤ fractionalCutCost G w z := (mc T).trans ht
  have hc : (fun v => w v-z v) = (fun v => (1/2:ℝ)*(w v+(-1)*f v)) := by
    funext v
    unfold z
    ring
  unfold fractionalCutCost at he
  rw [hc] at he
  unfold z at he
  rw [energy_scale,energy_scale,energy_affine,energy_affine] at he
  unfold surplus
  linarith only [he]

theorem MaxCut.independent_pair (mc : MaxCut G w S) (hw : Normalized w)
    {A B : Set V} (ha : IndependentSet G A) (hb : IndependentSet G B) :
    interaction G (restricted w A) (restricted w B) ≤ surplus G w S := by
  have hu (C : Set V) (v : V) : restricted w C v ≤ w v := by
    by_cases h : v ∈ C
    · simp [restricted,h]
    · simpa [restricted,h] using hw.1 v
  have h := mc.field (fun v => restricted w A v - restricted w B v) (by
    intro v
    constructor <;> linarith only [hu A v,hu B v,side_nonneg hw A v,side_nonneg hw B v])
  rw [energy_sub,energy_restricted_independent G w _ ha,energy_restricted_independent G w _ hb] at h
  linarith only [h]

theorem MaxCut.E475 (mc : MaxCut G w S) (tf : TriangleFree G) (hw : Normalized w) (r s : V) :
    interaction G (restricted w (neighborSites G r)) (restricted w (neighborSites G s))
       ≤ surplus G w S :=
  mc.independent_pair hw (neighborhood_independent G tf r) (neighborhood_independent G tf s)

theorem MaxCut.surplus_nonneg (mc : MaxCut G w S) (hw : Normalized w) :
    0 ≤ surplus G w S := by
  have h := mc.field (fun _ => 0) fun v => ⟨neg_nonpos.mpr (hw.1 v),hw.1 v⟩
  simpa [energy] using h

end
end L128
#print axioms L128.MaxCut.E475
