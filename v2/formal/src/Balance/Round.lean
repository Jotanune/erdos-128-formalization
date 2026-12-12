import Balance.Circuit

namespace L128.Balance
open Erdos128 L128.Universal L128.Universal.Fill Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {V R : Type*} [Fintype V] [Fintype R] {G : SimpleGraph V}
   {b : ℝ} {M : R → V → ℝ} {n j : ℕ}

theorem Plan.byrow (p : Plan G n b M) {a : R} {x : V} (ha : Frag (M a x)) :
    ∃ e, e ≠ a ∧ Frag (M e x) := by
  apply companion (fun r => M r x) (fun r=>p.nn r x) (fun r=>p.cap r x) (n:=1) _ ha
  simpa using p.row x

theorem Plan.bycol (p : Plan G n b M) {a : R} {x : V} (ha : Frag (M a x)) :
    ∃ y, y ≠ x ∧ Frag (M a y) :=
  companion (M a) (p.nn a) (p.cap a) (p.col a) ha

theorem circuit {M : Fin j → V → ℝ} (p : Plan G n b M) (hj : j ≤ 3)
    {a : Fin j} {x : V} (ha : Frag (M a x)) :
    ∃ e c y z, Circuit M a e c x y z := by
  obtain ⟨e,he,hb⟩ := p.byrow ha
  obtain ⟨y,hy,hby⟩ := p.bycol hb
  obtain ⟨z,hz,haz⟩ := p.bycol ha
  by_cases hay : 0 < M a y
  · exact ⟨e,a,y,y,he.symm,hy.symm,hy.symm,⟨ha.1,hay⟩,⟨hby.1,hb.1⟩,Or.inl rfl⟩
  by_cases hbz : 0 < M e z
  · exact ⟨e,a,z,z,he.symm,hz.symm,hz.symm,⟨ha.1,haz.1⟩,⟨hbz,hb.1⟩,Or.inl rfl⟩
  obtain ⟨c,hc,hcy⟩ := p.byrow hby
  obtain ⟨d,hd,hdz⟩ := p.byrow haz
  have ha' : c ≠ a := by rintro rfl;exact hay hcy.1
  have he' : d ≠ e := by rintro rfl;exact hbz hdz.1
  have hcd : c=d := by omega
  subst d
  exact ⟨e,c,y,z,he.symm,hz.symm,hy.symm,⟨ha.1,haz.1⟩,⟨hby.1,hb.1⟩,
    Or.inr ⟨ha',hc,hdz.1,hcy.1⟩⟩

theorem Plan.discrete (p : Plan G n b M) (hi : ¬∃ r x, Frag (M r x)) :
    ∃ χ : V → R, ∀ r x,M r x=if χ x=r then 1 else 0 := by
  have unique (x : V) : ∃ a : R, M a x=1 := by
    by_contra! h
    have hz (a : R) : M a x=0 :=
      le_antisymm (le_of_not_gt fun he => hi ⟨a,x,he,lt_of_le_of_ne (p.cap a x) (h a)⟩) (p.nn a x)
    have h₀ := p.row x
    simp [hz] at h₀
  choose χ hχ using unique
  refine ⟨χ,fun r x=>?_⟩
  split_ifs with he
  · rw [←he,hχ]
  · have hl : M (χ x) x+M r x ≤ 1 := by
      rw [←p.row x,←sum_pair (f:=fun a=>M a x) he]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _=>p.nn a x)
    exact le_antisymm (by linarith only [hl,hχ x]) (p.nn r x)

/-- Every feasible fractional plan on at most three columns with
integer column masses can be rounded without increasing total cost. -/
theorem round {M : Fin j → V → ℝ} (p : Plan G n b M) (hj : j ≤ 3) :
    ∃ χ : V → Fin j,
      (∀ r, (∑ i, if χ i=r then (1:ℝ) else 0)=(n:ℝ)) ∧
      (∑ r, energy G (fun i => if χ i=r then 1 else 0)) ≤ b := by
  by_cases hm : ∃ r x, Frag (M r x)
  · obtain ⟨a,x,ha⟩ := hm
    obtain ⟨e,c,y,z,hd⟩ := circuit p hj ha
    obtain ⟨M',hp,hl⟩ := shorten p hd
    exact round hp hj
  obtain ⟨χ,hχ⟩ := p.discrete hm
  have hm' : M = fun r x=>if χ x=r then 1 else 0 := by
    funext r x
    have eq := hχ r x
    split_ifs at eq ⊢ <;> exact eq
  exact ⟨χ,by simpa only [hm'] using p.col,by simpa only [hm'] using p.cost⟩
termination_by (sites M).card
decreasing_by exact hl

end
end L128.Balance
#print axioms L128.Balance.circuit
#print axioms L128.Balance.round
