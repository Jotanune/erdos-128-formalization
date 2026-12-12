import PetersenStability.Variance

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

/-- A direct trial with an extra unit of weight on the negative sites.
    It avoids a choice of an ordering when several prices tie. -/
theorem quantile {a : ℝ} (g : V → ℝ) (ha : 1/5≤a) (hm : ∑ i,A i=a)
    (hA : ∀ i,0≤A i) (hp : 0<h) (hu : h≤100001/1000000)
    (test : ∀ f : V → ℝ, (∀ i,0≤f i ∧ f i≤A i)→(∑ i,f i)=h→0≤av f g) :
    av A (fun i=>max (-g i) 0)≤101/100*av A g := by
  let z i := A i*((101:ℝ)/100+if g i<0 then 1 else 0)
  let m := ∑ i,z i
  have l (i : V) : 101/100*A i≤z i := by
    unfold z
    split_ifs <;> linarith only [hA i]
  have u (i : V) : z i≤201/100*A i := by
    unfold z
    split_ifs <;> linarith only [hA i]
  have m0 : 101/100*a≤m := by
    unfold m
    rw [←hm,mul_sum]
    exact sum_le_sum fun i _=>l i
  have mp : 0<m := by linarith only [ha,m0]
  have f (i : V) : 0≤h/m*z i ∧ h/m*z i≤A i := by
    refine ⟨mul_nonneg (div_nonneg hp.le mp.le)
      (by linarith only [l i,hA i]),?_⟩
    rw [div_mul_eq_mul_div,(div_le_iff₀ mp)]
    linarith only [mul_le_mul_of_nonneg_left (u i) hp.le,
      mul_le_mul_of_nonneg_right (show 201/100*h≤m by linarith only [hu,m0,ha]) (hA i)]
  have he := test _ f (by rw [←mul_sum]; exact div_mul_cancel₀ _ mp.ne')
  have E : av (fun i=>h/m*z i) g=h/m*(101/100*av A g-av A (fun i=>max (-g i) 0)) := by
    unfold av
    rw [mul_sum,mul_sub,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [z]
    by_cases q : g i<0
    · rw [if_pos q,max_eq_left (by linarith only [q])]
      ring
    rw [if_neg q,max_eq_right (by linarith only [not_lt.mp q])]
    ring
  rw [E] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (div_pos hp mp))

theorem quantile_abs {a : ℝ} (g : V → ℝ) (ha : 1/5≤a) (hm : ∑ i,A i=a)
    (hA : ∀ i,0≤A i) (hp : 0<h) (hu : h≤100001/1000000)
    (test : ∀ f : V → ℝ, (∀ i,0≤f i ∧ f i≤A i)→(∑ i,f i)=h→0≤av f g) :
    av A (fun i=>|g i|)≤151/50*av A g := by
  have h := quantile g ha hm hA hp hu test
  have E : (fun i=>|g i|)=(fun i=>g i+2*max (-g i) 0) := by
    funext i
    rcases le_total (g i) 0 with q|q
    · rw [abs_of_nonpos q,max_eq_left (by linarith only [q])]
      ring
    rw [abs_of_nonneg q,max_eq_right (by linarith only [q])]
    ring
  rw [E,av_add,av_mul]
  linarith only [h]

end
end L128.PetersenStability
#print axioms L128.PetersenStability.quantile
#print axioms L128.PetersenStability.quantile_abs

