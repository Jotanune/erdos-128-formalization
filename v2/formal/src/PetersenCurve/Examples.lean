import PetersenCurve.Normalize

namespace L128.PetersenCurve
open Erdos128 L128.Bound23 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

def Realised (r : ℝ) : Prop :=
  ∃ (V : Type) (hV : Fintype V) (G : SimpleGraph V) (w : V → ℝ),
    TriangleFree G ∧ @Normalized V hV w ∧ @Attains V hV G w r

namespace Examples

theorem lengths {q : ℚ} (hq : 1≤(q:ℝ)) :
    ∃ n b : ℕ, 0<b ∧ b≤n ∧ (q:ℝ) = n/(b:ℝ) := by
  have hp : 0<(q.den:ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at hq
  have h : (q.den:ℝ)≤q.num := by linarith only [(le_div_iff₀ hp).mp hq]
  have hi : (0:ℤ) ≤ q.num := by exact_mod_cast (show (0:ℝ)≤q.num by linarith)
  have he : (q.num.toNat:ℝ)=q.num := by exact_mod_cast Int.toNat_of_nonneg hi
  refine ⟨q.num.toNat,q.den,q.den_pos,?_,?_⟩
  · exact_mod_cast (h.trans he.symm.le)
  · rw [he,Rat.cast_def]

theorem edge : Realised (1/2) := by
  let G := (⊤ : SimpleGraph Bool)
  let w := fun _ : Bool => (1:ℝ)/2
  have hw : Normalized w := by
    constructor
    · intro v
      norm_num [w]
    · norm_num [w,Fintype.sum_bool]
  have tf : TriangleFree G := by
    rintro (_|_) (_|_) (_|_) <;> simp [G]
  let S : Set Bool := {true}
  have hs : IndependentSet G S := by
    rintro (_|_) (_|_) <;> simp [S,G]
  have ht : IndependentSet G Sᶜ := by
    rintro (_|_) (_|_) <;> simp [S,G]
  have hc : cut G w=budget (1/2) := by
    have H := cut_le G w S
    rw [cutInternalEnergy,energy_restricted_independent G w _ hs,
      energy_restricted_independent G w _ ht] at H
    unfold budget
    linarith only [H,cut_nn G hw]
  have HB : beta G w=height (1/2) := by
    refine le_antisymm (extension_upper tf hw (by linarith [start_data.2.1]) le_rfl hc.le) ?_
    obtain ⟨f,hf,he,-⟩ := minimum G hw
    rw [←he]
    norm_num [height]
    exact energy_nonneg _ (fun i=>(hf.1 i).1)
  refine ⟨Bool,inferInstance,G,w,tf,hw,hc,HB,⟨S,hs,?_⟩,?_⟩
  · norm_num [setMass,w,S,Fintype.sum_bool]
  · intro U hU
    have h : ¬(true ∈ U ∧ false ∈ U) := fun z => hU _ _ z.1 z.2 (by simp [G])
    by_cases ha : true ∈ U <;> by_cases hb : false ∈ U <;>
      first | exact False.elim (h ⟨ha,hb⟩) | norm_num [ha,hb,setMass,w,Fintype.sum_bool]

theorem rational (r : ℚ) (hr : 2/5≤(r:ℝ)) (hu : (r:ℝ)≤1/2) :
    Realised r := by
  rcases hu.eq_or_lt with he|hl
  · rw [he]
    exact edge
  let t : ℝ := 1/2-r
  let q : ℚ := (1-r)/(6*(1/2-r))
  have ht : 0<t := sub_pos.mpr hl
  have eq : (q:ℝ)=(1-r)/(6*t) := by unfold q t;push_cast;rfl
  have hp : 0<6*t := by positivity
  have hL : 1≤(q:ℝ) := by
    rw [eq]
    apply (le_div_iff₀ hp).mpr
    unfold t
    linarith only [hr]
  have hE : 6*t*(q:ℝ)=1-r := by
    rw [eq,mul_div_cancel₀ _ hp.ne']
  obtain ⟨n,b,hb,hn,hq⟩ := lengths hL
  letI : NeZero n := ⟨(hb.trans_le hn).ne'⟩
  obtain ⟨w,hw,h⟩ := scaled hn hb hq rfl hL hr hl rfl hE
  exact ⟨Label n,inferInstance,graph n b,w,no_three n b,hw,h⟩

end Examples
end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.Examples.rational

