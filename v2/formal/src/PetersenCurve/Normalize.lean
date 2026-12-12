import PetersenCurve.Raw
import PetersenCurve.Upper

namespace L128.PetersenCurve
open Erdos128 L128.Bound23 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {r : ℝ}

/-- The independence number is specified by a maximum, the bipartisation
    cost by a minimum, and the half cost uses the original optimization. -/
def Attains (G : SimpleGraph V) (w : V → ℝ) (r : ℝ) : Prop :=
  cut G w=budget r ∧ beta G w=height r ∧
  (∃ S, IndependentSet G S ∧ setMass w S=r) ∧
  (∀ U, IndependentSet G U → setMass w U≤r)

theorem attains (tf : TriangleFree G) (hw : Normalized w)
    (hr : 2/5≤r) (hu : r<1/2) (hc : cut G w ≤ budget r)
    (hb : NoCheapHalf G w (height r)) (ha : ∃ S, IndependentSet G S ∧ setMass w S=r) :
    Attains G w r := by
  obtain ⟨S,hS,hs⟩ := ordered G w
  have hh := start_data.2.1.le.trans hr
  obtain ⟨-,-,j,q,t⟩ := rigidity tf hw hh hu (hS.le.trans hc) hs (lower_beta hw hb)
  refine ⟨?_,t,ha,?_⟩
  · rw [←hS,cutInternalEnergy,j,q,zero_add]
  intro U hU
  by_contra! h
  have lo : 3/8 < setMass w U := by linarith
  have hi := independent_mass_lt_half_of_obstruction G hw _ (height_pos hh hu) hb U hU
  obtain ⟨f,hf,he⟩ := independent_completion G tf hw (setMass w U) (by linarith) U hU le_rfl
  rw [completion_cost lo hi.le] at he
  exact not_lt.mpr ((hb f hf).trans he) (height_decreasing (by linarith) h)

namespace Examples
variable {n b : ℕ} [NeZero n] {t L m : ℝ}

theorem scaled (hb : b≤n) (hp : 0<b) (he : L=n/(b:ℝ))
    (hm : m=3*L-1) (hL : 1≤L) (hr : 2/5≤r) (hu : r<1/2)
    (ht : t=1/2-r) (hE : 6*t*L=1-r) :
    ∃ w, Normalized w ∧ Attains (graph n b) w r := by
  have ht' : 0<t := by linarith
  have H : 2*m*t=r := by rw [hm];linarith only [ht,hE]
  have J : t*(2*m+6*L)=1 := by linarith only [H,hE]
  let w := fun i=>t*raw n b m i
  have hw : Normalized w := by
    refine ⟨fun i=>mul_nonneg ht'.le ?_,?_⟩
    · have h₀ : 0≤m := by linarith
      cases i <;> simp only [raw] <;> positivity
    · unfold w
      rw [←mul_sum,mass_raw he,J]
  refine ⟨w,hw,attains (no_three _ _) hw hr hu ?_ ?_ ?_⟩
  · apply (cut_le _ _ (first n)).trans
    unfold cutInternalEnergy
    rw [energy_restricted_independent _ _ _ first_indep,zero_add]
    have eq : restricted w (first n)ᶜ = fun i=>t*restricted (raw n b m) (first n)ᶜ i := by
      funext i
      unfold restricted w
      split_ifs <;> simp
    rw [eq,energy_scale,second_raw hb hp he]
    unfold budget
    rw [←ht,←hE]
    exact le_of_eq (by ring)
  · intro f hf
    let F : Label n→ℝ := fun i=>f i/t
    have low (i) : 0≤F i ∧ F i≤raw n b m i := by
      unfold F
      refine ⟨div_nonneg (hf.1 i).1 ht'.le,(div_le_iff₀ ht').mpr ?_⟩
      rw [mul_comm]
      exact (hf.1 i).2
    have cash : (∑ i,F i)=2*m+1 := by
      unfold F
      rw [←sum_div,hf.2,div_eq_iff ht'.ne']
      linarith only [H,ht]
    have val := lower_raw hb hp he hm hL low cash
    have eq : energy (graph n b) f=t^2*energy (graph n b) F := by
      rw [←energy_scale]
      apply congrArg
      funext i
      exact (mul_div_cancel₀ _ ht'.ne').symm
    rw [eq]
    apply le_trans _ (mul_le_mul_of_nonneg_left val (sq_nonneg t))
    unfold height
    rw [←ht]
    exact le_of_eq (by linarith only [congrArg (fun z=>z*t) H])
  · refine ⟨first n,first_indep,?_⟩
    have e : setMass w (first n) = t*setMass (raw n b m) (first n) := by
      unfold setMass w
      rw [mul_sum]
      exact sum_congr rfl fun i _=>by split_ifs <;> simp
    rw [e,first_raw,mul_comm,H]

end Examples
end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.Examples.scaled

