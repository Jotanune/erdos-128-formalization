import Balance.Round
import Balance.Two
import Selection.Input

namespace L128.Balance
open Erdos128 L128.Universal L128.Universal.Fill Finset
noncomputable section
set_option maxHeartbeats 1300000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {j : ℕ}

def Columns (j : ℕ) (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  ∃ X : Fin j → V → ℝ, (∀ a i, 0 ≤ X a i) ∧ (∀ i, ∑ a,X a i=w i) ∧
       (∀ a, ∑ i,X a i=1/(j:ℝ)) ∧ (∑ a, energy G (X a)) ≤ 1/(4*(j:ℝ)^2)

theorem from_two (h : Two G w) : Columns 2 G w := by
  obtain ⟨A,B,hp,ha,hb,he⟩ := h
  let X : Fin 2 → V → ℝ := fun a=>if a.val=0 then A else B
  refine ⟨X,?_,?_,?_,?_⟩
  · intro a i
    unfold X
    split_ifs
    · exact (hp i).1
    · exact (hp i).2.1
  · intro i
    simpa [X,Fin.sum_univ_succ] using (hp i).2.2
  · intro a
    unfold X
    split_ifs <;> norm_num [ha,hb]
  · norm_num [X,Fin.sum_univ_succ]
    linarith only [he]

theorem from_three (h : Three G w) : Columns 3 G w := by
  obtain ⟨A,B,C,hp,ha,hb,hc,he⟩ := h
  let X : Fin 3 → V → ℝ := fun a=>if a.val=0 then A else if a.val=1 then B else C
  refine ⟨X,?_,?_,?_,?_⟩
  · intro a i
    unfold X
    split_ifs
    · exact (hp i).1
    · exact (hp i).2.1
    · exact (hp i).2.2.1
  · intro i
    simpa [X,Fin.sum_univ_succ,add_assoc] using (hp i).2.2.2
  · intro a
    unfold X
    split_ifs <;> norm_num [ha,hb,hc]
  · norm_num [X,Fin.sum_univ_succ]
    linarith only [he]

theorem integral_columns (hj : j=2 ∨ j=3) {n : ℕ} (hn : j*n=Fintype.card V)
    (hp : 0 < Fintype.card V)
    (hc : Columns j G (fun _=>1/(Fintype.card V:ℝ))) :
    ∃ χ : V → Fin j,
      (∀ r, (∑ i, if χ i=r then (1:ℝ) else 0)=(Fintype.card V : ℝ)/j) ∧
      (∑ r, energy G (fun i => if χ i=r then 1 else 0)) ≤ (Fintype.card V : ℝ)^2/(4*(j:ℝ)^2) := by
  let N := (Fintype.card V:ℝ)
  have hN : 0 < N := by unfold N;exact_mod_cast hp
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have hn' : N/j=(n:ℝ) := by
    apply (div_eq_iff hj'.ne').mpr
    unfold N
    rw [mul_comm];exact_mod_cast hn.symm
  obtain ⟨X,hx,hv,hm,he⟩ := hc
  let Y := fun r i=>N*X r i
  have p : Plan G n (N^2/(4*(j:ℝ)^2)) Y := by
    refine ⟨fun a i => mul_nonneg hN.le (hx a i),?_,?_,?_⟩
    · intro i
      unfold Y
      rw [←mul_sum,hv]
      change N*(1/N)=1
      field_simp
    · intro a
      unfold Y
      rw [←mul_sum,hm,mul_one_div,hn']
    · unfold Y
      simp only [energy_scale,←mul_sum]
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left he (sq_nonneg N)
  obtain ⟨χ,hχ,hs⟩ := Balance.round p (by omega)
  exact ⟨χ,fun r=>(hχ r).trans hn'.symm,hs⟩

/-- Conversion to the precise unweighted input consumed by selection.
    This proof only needs nonempty vertex sets. -/
theorem plug
    (three : ∀ {I : Type u} [Fintype I] {G : SimpleGraph I} {w : I → ℝ},
      TriangleFree G → Normalized w → Three G w) : Selection.Partitions.{u} := by
  intro j hj
  refine ⟨1,?_⟩
  intro I _ A tf hp hd
  obtain ⟨n,hn⟩ := hd
  have hv : 0 < (Fintype.card I:ℝ) := by exact_mod_cast (show 0<Fintype.card I from hp)
  have hw : Normalized (fun _ : I=>1/(Fintype.card I:ℝ)) := by
    refine ⟨fun _=>by positivity,?_⟩
    simp [hv.ne']
  apply integral_columns hj hn.symm hp
  rcases hj with rfl|rfl
  · exact from_two (two tf hw)
  · exact from_three (three tf hw)
end
end L128.Balance
#print axioms L128.Balance.integral_columns
#print axioms L128.Balance.plug
