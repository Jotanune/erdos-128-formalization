import Main_ForestOuterLedger
namespace SparseHalfSuite.Cuts
noncomputable section

def cornerJ (T xh zl zh : ℝ) :=
  let lo := 4*T*(1-xh)^2
  let hi := min (2/47) (2/47+cutEnvelope xh-T)
  min ((1-zl)*lo+zl*hi) ((1-zh)*lo+zh*hi)

theorem lerp_between {a b l u t : ℝ} (low : l≤t) (high : t≤u) :
    min ((1-l)*a+l*b) ((1-u)*a+u*b)≤(1-t)*a+t*b := by
  rcases le_total a b with h|h
  · apply (min_le_left _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr h)]
  · apply (min_le_right _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr h)]

theorem outer_corners {T x z i L xl xh zl zh il ih Llo : ℝ}
    (phys : ForestOuter T x z i L) (tp : 0≤T) (x₀ : 1/3≤xl) (x₁ : xl≤x) (x₂ : x≤xh) (x₃ : xh≤1/2)
    (z₀ : 0≤z) (z₁ : zl≤z) (z₂ : z≤zh) (z₃ : z≤1) (i₁ : il≤ i) (i₂ : i≤ ih) (i₃ : ih≤2/47)
    (l₀ : 0≤Llo) (l₁ : Llo≤L) :
    let jlo := 4*T*(1-xh)^2
    let jhi := min (2/47) (2/47+cutEnvelope xl-T)
    let imin := max il (T+cornerJ T xh zl zh-cutEnvelope xl)
    let Pmax := if (1/25)/(1-1/42)^2< imin then ((3197/10000)-(1/42)^2/2)/(2*(1-(1/42)^2)) else (3197/10000)/2
    jlo≤jhi ∧ imin≤ ih ∧ imin+xl*(1-xl)*Llo≤Pmax := by
  intro jlo jhi imin Pmax
  obtain ⟨rx,sh,a,jlower,paid,_,_,density,tilted⟩:=phys
  let j := shoreJ T x z
  have psi₁ := envelope_decreasing x₀ x₁
  have psi₂ := envelope_decreasing rx x₂
  have sq := mul_self_le_mul_self (show 0≤1-xh by linarith only [x₃]) (show 1-xh≤1-x by linarith only [x₂])
  have lower : jlo≤4*T*(1-x)^2 := by dsimp [jlo];nlinarith only [mul_le_mul_of_nonneg_left sq (show 0≤4*T by linarith)]
  have upper : j≤jhi := le_min (by linarith only [a,i₂,i₃]) (by linarith only [paid,i₂,i₃,psi₁])
  have first : jlo≤jhi := lower.trans (jlower.trans upper)
  have bar := min_le_min_left (2/47:ℝ) (show 2/47+cutEnvelope xh-T≤2/47+cutEnvelope x-T by linarith only [psi₂])
  have cmp := add_le_add (mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr z₃)) (mul_le_mul_of_nonneg_left bar z₀)
  have jbound : cornerJ T xh zl zh≤j := by
    apply (lerp_between z₁ z₂).trans
    dsimp only [j,shoreJ]
    linarith only [cmp,show (1-z)*(4*T*(1-x)^2)+z*min (2/47) (2/47+cutEnvelope x-T)=
      4*T*(1-x)^2+z*(min (2/47) (2/47+cutEnvelope x-T)-4*T*(1-x)^2) by ring]
  have low : imin≤ i := max_le i₁ (by linarith only [jbound,paid,psi₁])
  have xprod : xl*(1-xl)≤x*(1-x) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr x₁) (show 0≤1-x-xl by linarith only [x₁,x₂,x₃])]
  have cross := mul_le_mul xprod l₁ l₀ (mul_nonneg (by linarith only [rx]) (by linarith only [sh]))
  refine ⟨first,low.trans i₂,?_⟩
  dsimp only [Pmax];split
  · next h => exact (add_le_add low cross).trans (tilted (h.trans_le low)).le
  · linarith only [low,cross,density]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.lerp_between
#print axioms SparseHalfSuite.Cuts.outer_corners
