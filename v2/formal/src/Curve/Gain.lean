import Curve.Combine

/- Fixed-mass lotteries with a density-dependent energy saving on a
reserve. The induction parameter is the support size, not the number
of vertices. Capacities can have any real nonnegative values. -/
namespace L128.Curve.Reserve
open Erdos128 Universal Universal.Fill
open OMA.Potential (support remove_support remove_all)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {U X : V → ℝ} {M q : ℝ}

theorem support_le (hx : Subweight U X) (hm : 0 < M) :
    (support (unit X M)).card ≤ (support U).card := by
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have hp := mul_pos hm (Finset.mem_filter.mp hi).2
  rw [recover X hm] at hp
  exact hp.trans_le (hx i).2

def Smaller (G : SimpleGraph V) (U : V → ℝ) :=
  ∀ X, Normalized X → (support X).card < (support U).card →
    ∀ q, 0 ≤ q → q ≤ 1 → Basic G X q

theorem select_at_site (tf : TriangleFree G) (hw : Normalized U) (ih : Smaller G U)
    (hq : 0 < q) (hq' : q ≤ 1/2) (hr : 0 < density G U)
    (hsite : ∀ i, 0 < U i →
        4*variance q*density G U ≤ (8*variance q+density G U)*weightedDegree G U i) :
    Basic G U q := by
  obtain ⟨i,hi,hD⟩ := choose_site G hw
  let A := restricted U (neighborSites G i)
  let B := restricted U (neighborSites G i)ᶜ
  obtain ⟨hB,hBmass,hBcost⟩ := remove_all tf hw.1 (t:=1/2) (by linarith only [hw.2]) i
  have hnB (j) : 0 ≤ B j := (hB j).1
  have hD' : 2*neighborSecondDegree G U i ≤ density G U := by
    unfold density
    linarith only [hBcost,energy_nonneg G (fun j => (hB j).1)]
  let p := Frame.fromRoot hq hq' hr (hsite i hi) hD hD'
  have ha : 0 < weightedDegree G U i := p.apos
  have hm : ∑ j,B j=p.d := by
    change (∑ j,restricted U (neighborSites G i)ᶜ j)=1-weightedDegree G U i
    linarith only [hBmass]
  have hsmall := (support_le (fun j => ⟨hnB j,le_rfl⟩) p.dpos).trans_lt (remove_support G U i ha)
  have he (j) : A j+B j=U j := by
    by_cases h : G.Adj i j <;> simp [A,B,restricted,neighborSites,h]
  have ha0 : energy G A=0 := energy_restricted_independent G _ _ (neighborhood_independent G tf i)
  have e : (fun j => A j+1*B j) = U := by funext j;simpa using he j
  have hcost : energy G U = energy G A + interaction G A B + energy G B := by
    conv_lhs => rw [← e,energy_affine]
    ring
  change energy G B = energy G U - neighborSecondDegree G U i at hBcost
  have geo : Geometry G U A B p := by
    refine ⟨he,?_,rfl,ha0,?_,?_,rfl⟩
    · intro j
      by_cases h : G.Adj i j <;> simp [A,restricted,neighborSites,h,hw.1 j]
    · change interaction G A B=neighborSecondDegree G U i
      linarith only [hcost,ha0,hBcost]
    · change 2*energy G B=2*energy G U-2*neighborSecondDegree G U i
      linarith only [hBcost]
  exact geo.conclude (ih _ (unit_normalized hnB hm p.dpos) hsmall)

theorem lower_half (tf : TriangleFree G) (hw : Normalized U) (ih : Smaller G U)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) : Basic G U q := by
  have hl : q < 1 := by linarith
  have hr : 0 ≤ density G U := mul_nonneg (by norm_num) (energy_nonneg G hw.1)
  rcases hq.eq_or_lt with hz|hp
  · exact basic_zero hw hq hl.le (by simp [← hz,discount,variance])
  rcases hr.eq_or_lt with hz|hr'
  · exact basic_zero hw hq hl.le (by simp [← hz,discount])
  obtain ⟨X,M,hX,hm,hM,hρ,hg,hsite⟩ := sublaw hw hp hl hr'
  have hν := unit_normalized (fun i => (hX i).1) hm hM
  have ih' : Smaller G (unit X M) := fun Y hY hk => ih Y hY (hk.trans_le (support_le hX hM))
  exact Basic.extend hw hX hm hM hq hl.le (select_at_site tf hν ih' hp hq' hρ hsite) hg

theorem normalized_law (tf : TriangleFree G) (hw : Normalized U)
    (n : ℕ) (hn : (support U).card ≤ n) : ∀ q, 0 ≤ q → q ≤ 1 → Basic G U q := by
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    have sm : Smaller G U := fun X hX hk => ih _ (hk.trans_le hn) hX le_rfl
    intro q hq hq'
    rcases le_total q (1/2) with hl|hl
    · exact lower_half tf hw sm hq hl
    have hu := (lower_half tf hw sm (sub_nonneg.mpr hq') (by linarith)).flip hw
    rwa [sub_sub_cancel] at hu

/-- Here the expected cost in Model counts each undirected edge once,
whereas density counts it twice. -/
theorem gain (tf : TriangleFree G) (hn : ∀ v, 0 ≤ U v) (hm : ∑ i,U i=M)
    (hp : 0 < M) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let r := density G U / M^2
    Model G U (q*M) q (M^2*(q^2*r-discount q r)/2) := by
  have hl := normalized_law tf (unit_normalized hn hm hp) _ le_rfl q hq hq'
  have he : density G U / M^2=density G (unit U M) := by
    rw [div_eq_iff (sq_pos_of_pos hp).ne']
    unfold density
    linarith only [unit_energy G U hp]
  dsimp only
  rw [he]
  apply (hl.scale hp (recover U hp)).weaken
  rw [← unit_energy G U hp]
  unfold density
  exact le_of_eq (by ring)

end
end L128.Curve.Reserve
#print axioms L128.Curve.Reserve.normalized_law
#print axioms L128.Curve.Reserve.gain
