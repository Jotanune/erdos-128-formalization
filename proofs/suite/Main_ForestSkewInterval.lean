import Main_ReferenceSkew
import Main_ForestMarkBias
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The lower bound on the unpurchased mass uses the same removal as
the signed imbalance. Both alternatives remain valid at a zero residual. -/
theorem removal_room {l q J s μ α y : ℝ} (yp : 0<y) (ind : y*l≤α) (pos : 0<s)
    (q0 : 0<q) (room : q≤1-l) (j0 : 0≤J)
    (buy : s*(2*l-1)≤s-2*μ-2*(1-q/(1-l))*J) :
    max (1-α/y) (μ/s)≤1-l := by
  have missing : 0<1-l := q0.trans_le room
  have factor := sub_nonneg.mpr ((div_le_one missing).mpr room)
  have non := mul_nonneg factor j0
  apply max_le
  · have frac : l≤α/y := (le_div_iff₀ yp).mpr (mul_comm l y ▸ ind)
    linarith only [frac]
  · apply (div_le_iff₀ pos).mpr;linarith only [buy,non]

theorem same_root_skew (π : V X) (p : capacities π) (ν : V Y) (v : capacities ν)
    (R : X→Y→Bool) (J : V X) {s μ q α y m₀ : ℝ} (pos : 0<s) (q0 : 0<q)
    (yp : 0<y) (m0 : 0≤m₀) (low : ∀ a,0<π a → m₀≤J a) :
    let l a := average ν (fun i=>bit (R a i))
    let σ := s-2*μ
    let L := average π l
    let m a := average ν (fun i=>signedBit (R a i))
    let M := average π (fun a=>|m a|)
    let rest := max (1-α/y) (μ/s)
    let top := (σ-2*(1-q/rest)*m₀)/s
    (∀ a,0<π a → y*l a≤α) → (∀ a,0<π a → q≤1-l a) →
    (∀ a,0<π a → s*(2*l a-1)≤σ-2*(1-q/(1-l a))*J a) →
    M≤1 ∧ M≤1-2*L+2*max 0 (σ/s) ∧
       (q<rest → 2*L-1≤top ∧ M≤1-2*L+2*max 0 top) := by
  intro l σ L m M rest top ind room buy
  have value a : m a=2*l a-1 := marked_sign_mean ν v (R a)
  have avg : average π m=2*L-1 := projection_average π p ν v R
  have cap := average_cap π p (fun a=>|m a|) 1 (fun a _=>marked_absolute_cap ν v (R a))
  have plain a (ha : 0<π a) : m a≤σ/s := by
    have r := room a ha
    have factor := sub_nonneg.mpr ((div_le_one (q0.trans_le r)).mpr r)
    have non := mul_nonneg factor (m0.trans (low a ha))
    rw [value];apply (le_div_iff₀ pos).mpr;linarith only [buy a ha,non]
  refine ⟨cap,(mean_skew π p m avg plain).2,?_⟩
  intro gap
  apply mean_skew π p m avg
  intro a ha
  have r := removal_room yp (ind a ha) pos q0 (room a ha) (m0.trans (low a ha)) (buy a ha)
  rw [value]
  exact corrected_skew q0.le gap r m0 (low a ha) pos (buy a ha) le_rfl
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.removal_room
#print axioms SparseHalfSuite.Cuts.same_root_skew
