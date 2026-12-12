import Selection.Sharpness

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset

theorem linear_selection (bcl : Partitions.{u}) (tf : TriangleFree G)
    (hn : ∀ v, 0 ≤ H v) (hm : ∑ v,H v=M) (hp : 0<M) (ha : 0≤a) (hu : a≤M)
    (c : V→ℝ) : ∃ f, PhysicalPortion H a f ∧
      energy G f+(∑ v,f v*c v) ≤ 8*a^3/(27*M)+(a/M)*(∑ v,H v*c v) := by
  obtain ⟨I,fi,π,F,hπ,hf,havg,he⟩:=selection bcl tf hn hm hp ha hu
  let price (i : I) := ∑ v,F i v*c v
  obtain ⟨i,hi⟩:=mass_max (fun i=>-(energy G (F i)+price i)) hπ.2 one_pos
  have hh (j : I) : energy G (F i)+price i ≤ energy G (F j)+price j := neg_le_neg_iff.mp (hi j)
  have hlo:=mean_mono hπ.1 hh
  have hlin : lawMean π price=a/M*∑ v,H v*c v := by
    unfold lawMean price
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [←mul_assoc,←havg v]
    unfold lawMean
    simp only [sum_mul,mul_assoc]
  rw [lawMean_const hπ,lawMean_add,hlin] at hlo
  exact ⟨F i,hf i,hlo.trans (add_le_add he le_rfl)⟩

theorem cut_selection (bcl : Partitions.{u}) (tf : TriangleFree G)
    {w X Y : V→ℝ} {t y : ℝ} (hx : ∀ v,0 ≤ X v) (hy : ∀ v,0 ≤ Y v)
    (hw : ∀ v,X v+Y v=w v) (hm : ∑ v,X v=1/2-t) (hn : ∑ v,Y v=y)
    (ht : 0 ≤ t) (he : y=1/2+t) :
    ∃ f, PhysicalHalf w f ∧
      energy G f ≤ energy G X+(t/y)*interaction G X Y+8*t^3/(27*y) ∧
      2*y*(energy G Y+energy G f) ≤
        energy G X+energy G Y+2*energy G w*t+16/27*t^3 := by
  have hp : 0 < y := by linarith
  obtain ⟨P,hP,hc⟩:=linear_selection bcl tf hy hn hp ht (by linarith) (weightedDegree G X)
  rw [←interaction_eq_degree_sum,←interaction_eq_degree_sum] at hc
  refine ⟨fun v=>X v+P v,?_,?_⟩
  · constructor
    · intro v
      exact ⟨add_nonneg (hx v) (hP.1 v).1, (add_le_add le_rfl (hP.1 v).2).trans_eq (hw v)⟩
    · rw [sum_add_distrib,hm,hP.2];ring
  · have hf := energy_affine G X P 1
    have hg := energy_affine G X Y 1
    simp only [one_mul,one_pow,hw] at hf hg
    have hh : energy G (fun v=>X v+P v) ≤ energy G X+(t/y)*interaction G X Y+8*t^3/(27*y) :=
      by linarith only [hf,hc]
    refine ⟨hh,?_⟩
    have hmul := mul_le_mul_of_nonneg_left hh hp.le
    have hi : y*(energy G X+t/y*interaction G X Y+8*t^3/(27*y)) =
        y*energy G X+t*interaction G X Y+8*t^3/27 := by
      field_simp
      ring
    rw [hi] at hmul
    rw [hg,he]
    rw [he] at hmul
    linarith only [hmul]

end
end L128.Selection
#print axioms L128.Selection.linear_selection
#print axioms L128.Selection.cut_selection
