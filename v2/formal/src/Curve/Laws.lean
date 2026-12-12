import Curve.Discount
import Mathlib.Data.Fintype.Sum

/- Finite lotteries, including non-scalar conditional marginals before
mixing. All atoms have exact mass; zero capacities are allowed. -/
namespace L128.Curve.Reserve
open Erdos128 Universal Universal.Fill
noncomputable section
set_option maxHeartbeats 1300000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {U X A B F H : V → ℝ}
variable {a M q z p C D J f y : ℝ}

def Lottery (G : SimpleGraph V) (U : V → ℝ) (a : ℝ) (F : V → ℝ) (C : ℝ) : Prop :=
  ∃ (I : Type u) (_ : Fintype I) (π : I → ℝ) (Y : I → V → ℝ),
    Normalized π ∧ (∀ i, PhysicalPortion U a (Y i)) ∧
    (∀ v, lawMean π (fun i => Y i v) = F v) ∧ lawMean π (fun i => energy G (Y i)) ≤ C

theorem Lottery.model (h : Lottery G U a F C) (hm : ∀ i,F i = q*U i) :
    Model G U a q C := by
  obtain ⟨I,fi,π,Y,hπ,hf,he,hc⟩ := h
  exact ⟨I,fi,π,Y,hπ,hf,fun v => (he v).trans (hm v),hc⟩

theorem Lottery.mix (h : Lottery G U a F C) (k : Lottery G U a H D)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : ∀ v,p*F v+(1-p)*H v=q*U v)
    (hc : p*C+(1-p)*D ≤ J) : Model G U a q J := by
  obtain ⟨I,fi,π,Y,hπ,hY,he,hYc⟩ := h
  obtain ⟨K,fk,τ,Z,hτ,hZ,hz,hZc⟩ := k
  let μ : I ⊕ K → ℝ := Sum.elim (fun i => p*π i) (fun j => (1-p)*τ j)
  let W : I ⊕ K → V → ℝ := Sum.elim Y Z
  have hn := sub_nonneg.mpr hp'
  have hμ : Normalized μ := by
    constructor
    · intro i
      cases i with
      | inl i => exact mul_nonneg hp (hπ.1 i)
      | inr j => exact mul_nonneg hn (hτ.1 j)
    · simp only [μ,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum,hπ.2,hτ.2]
      ring
  have mean (g : (V → ℝ) → ℝ) : lawMean μ (fun i => g (W i)) =
      p*lawMean π (fun i => g (Y i))+(1-p)*lawMean τ (fun j => g (Z j)) := by
    simp only [lawMean,Fintype.sum_sum_type,μ,W,Sum.elim_inl,Sum.elim_inr,Finset.mul_sum,mul_assoc]
  refine ⟨I ⊕ K,inferInstance,μ,W,hμ,?_,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact hY i
    | inr j => exact hZ j
  · intro v
    exact (mean (fun g => g v)).trans (by rw [he,hz];exact hm v)
  · rw [mean (energy G)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hYc hp)
      (mul_le_mul_of_nonneg_left hZc hn)).trans hc

theorem add_fraction (h : Model G B a y C) (ha : ∀ i, 0 ≤ A i)
    (hs : ∀ i, A i+B i=U i) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (hm : f*(∑ i,A i)+a=M) :
    Lottery G U M (fun v => f*A v+y*B v)
      (f^2*energy G A + f*y*interaction G A B+C) := by
  obtain ⟨I,fi,π,Y,hπ,hY,he,hYc⟩ := h
  refine ⟨I,fi,π,fun i v => f*A v + 1*Y i v,hπ,?_,?_,?_⟩
  · intro i
    simp only [one_mul]
    refine ⟨fun v => ⟨add_nonneg (mul_nonneg hf (ha v)) ((hY i).1 v).1,?_⟩,?_⟩
    · exact (add_le_add (mul_le_of_le_one_left (ha v) hf') ((hY i).1 v).2).trans_eq (hs v)
    · rw [Finset.sum_add_distrib,← Finset.mul_sum,(hY i).2,hm]
  · intro v
    simp only [one_mul,lawMean_add,lawMean_const hπ,he]
  · have hi : lawMean π (fun i => interaction G (fun v => f*A v) (Y i)) =
        f*y*interaction G A B := by
      rw [mean_interaction]
      simp only [he]
      rw [interaction_scale,interaction_symm,interaction_scale,interaction_symm]
      ring
    simp only [energy_affine]
    simp only [one_pow,one_mul,lawMean_add,lawMean_const hπ,hi,energy_scale]
    exact add_le_add_left hYc _

def Basic (G : SimpleGraph V) (U : V → ℝ) (q : ℝ) :=
  Model G U q q (q^2*energy G U-discount q (density G U)/2)

theorem basic_zero (hw : Normalized U) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : discount q (density G U) = 0) : Basic G U q := by
  apply Model.deterministic
  · refine ⟨fun i => ⟨mul_nonneg hq (hw.1 i),mul_le_of_le_one_left (hw.1 i) hq'⟩,?_⟩
    rw [← Finset.mul_sum,hw.2,mul_one]
  · rw [h];simp

theorem Basic.flip (h : Basic G U q) (hw : Normalized U) : Basic G U (1-q) := by
  have k := Model.affine h hw 1 (-1) zero_le_one le_rfl (by norm_num) (by norm_num)
  rw [show (1:ℝ)+ -1*q = 1-q by ring] at k
  apply k.weaken
  rw [discount_flip];exact le_of_eq (by ring)

theorem Basic.scale (h : Basic G X q) (hp : 0 < M) (he : ∀ i, M*X i = U i) :
    Model G U (q*M) q (q^2*energy G U-M^2*discount q (density G X)/2) := by
  have hc := Model.scale h hp.le
  have hE : M^2*energy G X = energy G U := by
    rw [← energy_scale];simp only [he]
  simp only [he] at hc
  rw [mul_comm q M]
  apply hc.weaken
  rw [← hE]; exact le_of_eq (by ring)

theorem Basic.extend (hw : Normalized U) (hx : Subweight U X)
    (hm : ∑ i,X i = M) (hM : 0 < M) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : Basic G (unit X M) q)
    (hg : discount q (density G U) ≤ M^2*discount q (density G (unit X M))) :
    Basic G U q := by
  let A := fun i => U i-X i
  have split : ∀ i,A i+X i=U i := fun i => sub_add_cancel _ _
  have ha (i) : 0 ≤ A i := sub_nonneg.mpr (hx i).2
  have hcost : energy G U = energy G A + interaction G A X + energy G X := by
    have e : (fun i => A i+1*X i) = U := by funext i;simpa using split i
    conv_lhs => rw [← e,energy_affine]
    ring
  have law := add_fraction (h.scale hM (recover X hM)) ha split hq hq' (M:=q) (by
    unfold A
    rw [Finset.sum_sub_distrib,hw.2,hm];ring)
  apply (law.model (q:=q) (by intro i;rw [← mul_add,split])).weaken
  rw [hcost]
  linarith only [hg]

end
end L128.Curve.Reserve
#print axioms L128.Curve.Reserve.Lottery.mix
#print axioms L128.Curve.Reserve.Basic.extend

