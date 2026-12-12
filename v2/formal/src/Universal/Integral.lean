import Universal.Round
import OMA.Sparse

/-! Uniform capacities. Select precisely floor(n/2) vertices, with no
rounding error in energy. OMA's degree count identifies the induced edges. -/
namespace L128.Round
open Erdos128
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {V : Type} [Fintype V] {G : SimpleGraph V} {f : V → ℝ} {b : ℝ}

def full (f : V → ℝ) : Finset V := Finset.univ.filter fun v => f v = 1

def mask (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

theorem mem_full {v : V} : v ∈ full f ↔ f v = 1 := by simp [full]

theorem mask_bounds (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) (v : V) :
    0 ≤ mask (full f) v ∧ mask (full f) v ≤ f v := by
  by_cases hv : f v = 1
  · simp [mask,mem_full,hv]
  · simp [mask,mem_full,hv,(hf v).1]

theorem mask_mass (S : Finset V) : ∑ v, mask S v = (S.card:ℝ) := by
  simp [mask,← Finset.sum_filter]

theorem card_bounds (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    (hi : (inside (fun _ => 1) f).card ≤ 1) :
    ((full f).card:ℝ) ≤ ∑ v, f v ∧ (∑ v, f v) < ((full f).card:ℝ) + 1 := by
  constructor
  · rw [← mask_mass]
    exact Finset.sum_le_sum fun v _ => (mask_bounds hf v).2
  · let T := inside (fun _ => 1) f
    have hz : (∑ v ∈ T, f v) < 1 := by
      by_cases h : T.Nonempty
      · obtain ⟨v,hv⟩ := h
        have he : T = {v} := by
          ext x
          rw [Finset.mem_singleton]
          exact ⟨fun hx => Finset.card_le_one.mp hi _ hx _ hv,fun e => e.symm ▸ hv⟩
        rw [he,Finset.sum_singleton]
        exact (mem.mp hv).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
        norm_num
    have hp (v : V) : f v = mask (full f) v + if v ∈ T then f v else 0 := by
      by_cases h : f v = 1
      · simp [mask,mem_full,T,mem,h]
      by_cases k : f v = 0
      · simp [mask,mem_full,k]
      have ht : v ∈ T := mem.mpr ⟨lt_of_le_of_ne (hf v).1 (Ne.symm k),lt_of_le_of_ne (hf v).2 h⟩
      simp [mask,mem_full,h,ht]
    have he := Finset.sum_congr (s₁:=Finset.univ) rfl (fun v _ => hp v)
    rw [Finset.sum_add_distrib,mask_mass,← Finset.sum_filter] at he
    have hT : Finset.univ.filter (fun v => v ∈ T) = T := by ext v; simp
    rw [hT] at he
    linarith only [he,hz]

theorem floor_card (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    (hm : ∑ v, f v = (Fintype.card V:ℝ)/2) (hi : (inside (fun _ => 1) f).card ≤ 1) :
    (full f).card = Fintype.card V / 2 := by
  obtain ⟨ha,hb⟩ := card_bounds hf hi
  rw [hm] at ha hb
  have h₁ : 2*(full f).card ≤ Fintype.card V := by
    exact_mod_cast (show 2*((full f).card:ℝ) ≤ Fintype.card V by linarith)
  have h₂ : Fintype.card V < 2*((full f).card+1) := by
    exact_mod_cast (show (Fintype.card V:ℝ) < 2*(((full f).card:ℝ)+1) by linarith)
  omega

theorem mask_energy (G : SimpleGraph V) (S : Finset V) :
    energy G (mask S) = ((G.induce (S : Set V)).edgeSet.ncard:ℝ) := by
  have h := congrArg (fun z : Nat => (z:ℝ)) (OMA.two_mul_induce G S)
  dsimp only at h
  push_cast at h
  unfold energy
  apply (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  rw [mul_comm]
  refine Eq.trans ?_ h.symm
  have hs : ∀ F : V → ℝ, (∑ v ∈ S, F v) = ∑ v, if v ∈ S then F v else 0 := by
    intro F
    rw [← Finset.sum_filter]
    congr 1
    ext v; simp
  rw [hs]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S
  · simp only [hv,if_true]
    calc
      _ = ∑ u, if u ∈ S ∧ G.Adj v u then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : u ∈ S <;> by_cases he : G.Adj v u <;> simp [mask,hv,hu,he]
      _ = _ := by
        rw [← Finset.sum_filter]
        have he : Finset.univ.filter (fun u => u ∈ S ∧ G.Adj v u) = S.filter (G.Adj v) := by
          ext u; simp
        simp [he]
  · simp [mask,hv]

def uniform (V : Type) [Fintype V] : V → ℝ := fun _ => 1/(Fintype.card V:ℝ)

theorem normalized (hN : 0 < Fintype.card V) : Normalized (uniform V) := by
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast hN
  refine ⟨fun v => div_nonneg zero_le_one hp.le,?_⟩
  simp [uniform,hp.ne']

theorem extract (G : SimpleGraph V) (hN : 0 < Fintype.card V)
    (hf : PhysicalHalf (uniform V) f) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.induce (S:Set V)).edgeSet.ncard:ℝ) ≤ (Fintype.card V:ℝ)^2*energy G f := by
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by unfold n; exact_mod_cast hN
  let z := fun v => n*f v
  have hz (v : V) : 0 ≤ z v ∧ z v ≤ 1 := by
    refine ⟨mul_nonneg hn.le (hf.1 v).1,?_⟩
    have h : f v ≤ 1/n := (hf.1 v).2
    exact (mul_le_mul_of_nonneg_left h hn.le).trans_eq (by field_simp)
  obtain ⟨g,hg,hm,he,hi⟩ := round G (w:=fun _ => 1) (f:=z) hz
  have hs : (∑ v, g v) = (Fintype.card V:ℝ)/2 := by
    rw [hm]
    unfold z n
    rw [← Finset.mul_sum,hf.2]
    ring
  refine ⟨full g,floor_card hg hs hi,?_⟩
  rw [← mask_energy]
  apply le_trans (energy_mono G (fun v => (mask_bounds hg v).1) (fun v => (mask_bounds hg v).2))
  exact he.trans_eq (energy_scale G f n)

end
end L128.Round
#print axioms L128.Round.extract
