import Tariff.TangentLink

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
open Filter Topology
open Universal (Subweight)
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w Q P F : V → ℝ} {A : V → V → ℝ}

open Potential

def Grid := ∀ k : ℝ, cutoff ≤ k → k≤1/2 → ∀ u : ℝ, 0≤u → u≤cutoff → 0 < bridge k u

theorem Step.impossible {k d : ℝ} (t : Step G w A Q k d) (grid : Grid) : False := by
  apply t.contradict (Step.slopeAt k d)
  intro i
  rcases le_total k (D A Q i) with h|h
  · exact (t.long_case i h).trans_lt (t.big _)
  rcases le_total cutoff (k-D A Q i) with hi|hi
  · exact (t.far_case i hi).trans_lt (t.middle _ h)
  exact (t.near_case i h hi).trans_lt (t.small _ h hi
    (grid _ t.lo.le t.hi _ (sub_nonneg.mpr h) hi))

def potential (A : V → V → ℝ) (P : V → ℝ) := E A P-cub (mass P-1/2)
theorem cp (A : V → V → ℝ) : Continuous (potential A) := by
  have t : Continuous fun F : V → ℝ=>mass F-1/2 :=
    totalMass_continuous.sub continuous_const
  exact (energy_cont A).sub (((continuous_const.add (continuous_const.mul t)).add
    (continuous_const.mul (t.pow 2))).add (continuous_const.mul (t.pow 3)))

theorem tailProof (grid : Grid) (h : Scene G w A) (hh : High A w (1/50))
    (hp : Subweight w P) (hl : 1/2+cutoff ≤ mass P) :
    cub (mass P-1/2) < E A P := by
  have ht (F : V→ℝ) (hf : Subweight w F) (hr : mass F=1/2+cutoff) :
      0 < potential A F := by
    have hu:=initial h hh hf (by rw [hr];unfold cutoff;norm_num) hr.le
    unfold potential cub
    rw [hr] at hu ⊢
    unfold cutoff a v c at *
    norm_num at hu ⊢
    linarith only [hu]
  by_contra! hbad
  have hm : mass P≤1 := (mass_le fun i=>(hp i).2).trans h.hw.2.le
  obtain ⟨Q,hq,hlq,huq,eq,hi⟩:=contact _ (cp A) (by unfold cutoff;norm_num) ht hp hl
    hm (sub_nonpos.mpr hbad)
  let k := mass Q-1/2
  have hk : cutoff < k := by unfold k;linarith only [hlq]
  have hk' : k≤1/2 := by unfold k;linarith only [huq]
  have he : mass Q = massAt k := by unfold k massAt;ring
  have hy : 0 < massAt k := by unfold massAt;unfold cutoff at hk;linarith only [hk]
  have H : Step G w A Q k (topD k/massAt k) :=
    ⟨h,hh,hq,hk,hk',he,sub_eq_zero.mp eq,div_mul_cancel₀ _ hy.ne',
      fun F hs h₁ h₂=>sub_pos.mp (hi F hs h₁ h₂)⟩
  exact H.impossible grid

theorem scaled (h : Scene G w A) (hh : High A w (1/50))
    (hp : Subweight w P) (hl : 1/2+cutoff ≤ mass P) :
    (1/50)*(mass P)^2/((1/2-cutoff)*(1/2+cutoff)) ≤ E A P := by
  let m:ℝ:=1/2+cutoff
  have hz : 0<m := by unfold m cutoff;norm_num
  have ht:=hz.trans_le hl
  obtain ⟨hs,hf⟩:=proportional hp hz.le ht hl
  have he:=initial h hh hs (by rw [hf];unfold m cutoff;norm_num) hf.le
  rw [hf,scaling h] at he
  unfold m at he
  unfold cutoff at he ⊢
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos ht)] at he
  norm_num at he ⊢
  linarith only [he]

end
end L128.Tariff
#check L128.Tariff.Step.impossible
#print axioms L128.Tariff.Step.impossible
#check L128.Tariff.tailProof
#print axioms L128.Tariff.tailProof
#check L128.Tariff.scaled
#print axioms L128.Tariff.scaled
