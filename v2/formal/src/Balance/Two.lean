import Balance.Root

/- The neighbourhood cut of Balogh, Clemen and Lidický. For fractional
   columns no finite-size error occurs, so the non-strict estimate
   obtained by the reciprocal argument suffices on the full domain. -/
namespace L128.Balance
open Erdos128 L128.Selection L128.Universal L128.Universal.Fill Finset
noncomputable section
set_option maxHeartbeats 900000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

theorem two (tf : TriangleFree G) (hw : Normalized w) : Two G w := by
  rcases le_total (2*energy G w) (1/4) with low|high
  · have hm : ∑ v,(1/2:ℝ)*w v = 1/2 := by rw [←mul_sum,hw.2,mul_one]
    refine ⟨fun v=>1/2*w v,fun v=>1/2*w v,fun v=>?_,hm,hm,?_⟩
    · have h := hw.1 v;exact ⟨by positivity,by positivity,by ring⟩
    · rw [energy_scale]
      linarith only [low]
  obtain ⟨i,hi,hg⟩ := root G hw
  let d := weightedDegree G w i
  rcases le_total (1/2) d with hd|hd
  · obtain ⟨A,hA,hE⟩ := piece tf hw.1 (by norm_num : (0:ℝ)<1/2) (v:=i) hd
    let B (v : V) := w v-A v
    have hn (v : V) : 0 ≤ B v := sub_nonneg.mpr (hA.1 v).2
    have hb : ∑ v,B v = 1/2 := by
      unfold B
      rw [sum_sub_distrib,hw.2,hA.2]
      norm_num
    refine ⟨A,B,fun v=>⟨(hA.1 v).1,hn v,by unfold B; ring⟩,hA.2,hb,?_⟩
    have hu := weighted_mantel G tf B hn
    rw [hb] at hu
    linarith only [hu,hE]
  let A := side G w i
  let B := outside G w i
  let T := interaction G A B
  let p := (1/2-d)/(1-d)
  have hc : 0 < 1-d := by linarith
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hd) hc.le
  have hu : p ≤ 1 := (div_le_one hc).mpr (by linarith)
  have hm : p*(1-d)=1/2-d := div_mul_cancel₀ _ hc.ne'
  have hs : Selection.Split G w A B d (1-d) := neigh_split tf hw.1 hw.2 i
  have hl := hs.portion (x:=1) zero_le_one le_rfl hp hu (c:=1/2) (by linarith only [hm])
  have hr := hs.portion (x:=0) le_rfl zero_le_one (sub_nonneg.mpr hu)
    (sub_le_self 1 hp) (c:=1/2) (by linarith only [hm])
  refine ⟨_,_,fun x=>⟨(hl.1 x).1,(hr.1 x).1,?_⟩,hl.2,hr.2,?_⟩
  · linarith only [hs.join x]
  obtain ⟨ht,hg',hh⟩ := cauchy tf hw hi high hg
  have he : p*T+(p^2+(1-p)^2)*((2*energy G w)/2-T) ≤ 1/16 :=
    cut_scalar high hd ht hg' hh
  rw [hs.cost,hs.cost]
  have equal : 2*energy G w/2-T=energy G B := by unfold T;linarith only [hs.total]
  rw [equal] at he
  unfold T at he
  linarith only [he]

theorem large_three (tf : TriangleFree G) (hw : Normalized w)
    {i : V} (hd : 1/3 ≤ weightedDegree G w i) : Three G w := by
  obtain ⟨A,hA,hE⟩ := piece tf hw.1 (by norm_num : (0:ℝ)<1/3) hd
  let u := fun v=>3/2*(w v-A v)
  have hu : Normalized u := by
    refine ⟨fun v=>mul_nonneg (by norm_num) (sub_nonneg.mpr (hA.1 v).2),?_⟩
    unfold u
    rw [←mul_sum,sum_sub_distrib,hw.2,hA.2]
    norm_num
  obtain ⟨B,C,hbc,hb,hc,he⟩ := two tf hu
  refine ⟨A,fun v=>2/3*B v,fun v=>2/3*C v,?_,hA.2,?_,?_,?_⟩
  · intro v
    obtain ⟨h₁,h₂,h₃⟩ := hbc v
    unfold u at h₃
    exact ⟨(hA.1 v).1,by positivity,by positivity,by linarith only [h₃]⟩
  · rw [←mul_sum,hb];norm_num
  · rw [←mul_sum,hc];norm_num
  · rw [energy_scale,energy_scale,hE]
    linarith only [he]
end
end L128.Balance
#print axioms L128.Balance.two
#print axioms L128.Balance.large_three
