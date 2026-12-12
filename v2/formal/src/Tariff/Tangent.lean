import Tariff.Potential
namespace L128.Tariff.Potential
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9990000
set_option maxRecDepth 8192

theorem long0a (x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 < long (479/5000+2021/5000*x) := by
  have he : 3524780273437500000000000000000000000000000000000000000000000000000000 * long (479/5000+2021/5000*x) =
      1 + (x^0*(1-x)^12*(220259241625279965468853562016589812578029419131927173194585572600) +
        x^1*(1-x)^11*(9321806440121773373648994810563034126064544280200857419295331117988) +
        x^2*(1-x)^10*(110961025879132378318066037484349299177558669164014177870543306499934) +
        x^3*(1-x)^9*(679462214146811348625188769148785789029593520426687817402949499999780) +
        x^4*(1-x)^8*(2577708056087031248534196268234962863433464238345558862289437499999505) +
        x^5*(1-x)^7*(6585921660334864940496489172543833358560254209039115898749999999999208) +
        x^6*(1-x)^6*(11804142013640107839627531500025174544781552229060604687499999999999076) +
        x^7*(1-x)^5*(15090032816823183407040237170347527291472325878617187499999999999999208) +
        x^8*(1-x)^4*(13733323993312412381652905312504444917256072790527343749999999999999505) +
        x^9*(1-x)^3*(8711057199911986764837122736695759993495874023437499999999999999999780) +
        x^10*(1-x)^2*(3665510687647386904296368951327228933990478515624999999999999999999934) +
        x^11*(1-x)^1*(920600144433808482871441782226996307373046874999999999999999999999988) +
        x^12*(1-x)^0*(104529806283004833217927070087528228759765624999999999999999999999999)) := by
    unfold long tilt topD cub massAt a v c
    ring
  have hbx := sub_nonneg.mpr hx₁
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 3524780273437500000000000000000000000000000000000000000000000000000000)
  rw [he]
  positivity

theorem long0 (z : ℝ) (hl : 479/5000 ≤ z) (hr : z ≤ 1/2) :
    0 < long z := by
  let x:=(z-479/5000)/(2021/5000)
  have h₁ : 0 ≤ x := div_nonneg (by linarith only [hl]) (by norm_num)
  have h₂ : x≤1 := (div_le_one (by norm_num : (0:ℝ)<2021/5000)).mpr (by linarith only [hr])
  have e : 479/5000+2021/5000*x=z := by unfold x;ring
  have H := long0a x h₁ h₂
  rwa [e] at H
theorem long_pos (k : ℝ) (hl : cutoff ≤ k) (hr : k ≤ 1/2) : 0 < long k := long0 _ hl hr

theorem room0a (x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 < room (479/5000+2021/5000*x) := by
  have he : 1875000000000000 * room (479/5000+2021/5000*x) =
      1 + (x^0*(1-x)^3*(448866568713902) +
        x^1*(1-x)^2*(1561931713288497) +
        x^2*(1-x)^1*(1703797488749997) +
        x^3*(1-x)^0*(587240624999999)) := by
    unfold room topD cub massAt a v c
    ring
  have hbx := sub_nonneg.mpr hx₁
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 1875000000000000)
  rw [he]
  positivity

theorem room0 (z : ℝ) (hl : 479/5000 ≤ z) (hr : z ≤ 1/2) :
    0 < room z := by
  let x:=(z-479/5000)/(2021/5000)
  have h₁ : 0 ≤ x := div_nonneg (by linarith only [hl]) (by norm_num)
  have h₂ : x≤1 := (div_le_one (by norm_num : (0:ℝ)<2021/5000)).mpr (by linarith only [hr])
  have e : 479/5000+2021/5000*x=z := by unfold x;ring
  have H := room0a x h₁ h₂
  rwa [e] at H
theorem room_pos (k : ℝ) (hl : cutoff ≤ k) (hr : k ≤ 1/2) : 0 < room k := room0 _ hl hr

theorem slope0a (x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 < slope (479/5000+2021/10000*x) := by
  have he : 750000000000000000000000000000000000 * slope (479/5000+2021/10000*x) =
      1 + (x^0*(1-x)^6*(504961405731635750846681395825727) +
        x^1*(1-x)^5*(2564229448014540668253742540853178) +
        x^2*(1-x)^4*(5244163489346403981282477225786465) +
        x^3*(1-x)^3*(5500689596841649837728161589004300) +
        x^4*(1-x)^2*(3103902949716499690735690912306605) +
        x^5*(1-x)^1*(891265669600506594410266551147318) +
        x^6*(1-x)^0*(103156296633326083308025977102776)) := by
    unfold slope topD cub massAt a v c
    ring
  have hbx := sub_nonneg.mpr hx₁
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 750000000000000000000000000000000000)
  rw [he]
  positivity

theorem slope0 (z : ℝ) (hl : 479/5000 ≤ z) (hr : z ≤ 2979/10000) :
    0 < slope z := by
  let x:=(z-479/5000)/(2021/10000)
  have h₁ : 0 ≤ x := div_nonneg (by linarith only [hl]) (by norm_num)
  have h₂ : x≤1 := (div_le_one (by norm_num : (0:ℝ)<2021/10000)).mpr (by linarith only [hr])
  have e : 479/5000+2021/10000*x=z := by unfold x;ring
  have H := slope0a x h₁ h₂
  rwa [e] at H

theorem slope1a (x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 < slope (2979/10000+2021/10000*x) := by
  have he : 750000000000000000000000000000000000 * slope (2979/10000+2021/10000*x) =
      1 + (x^0*(1-x)^6*(103156296633326083308025977102776) +
        x^1*(1-x)^5*(346609889999406405286045174085994) +
        x^2*(1-x)^4*(380624051710998745114584026999985) +
        x^3*(1-x)^3*(184914678202257241030859999999980) +
        x^4*(1-x)^2*(189954325450229973674999999999985) +
        x^5*(1-x)^1*(233799123757347749999999999999994) +
        x^6*(1-x)^0*(91588445135624999999999999999999)) := by
    unfold slope topD cub massAt a v c
    ring
  have hbx := sub_nonneg.mpr hx₁
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 750000000000000000000000000000000000)
  rw [he]
  positivity

theorem slope1 (z : ℝ) (hl : 2979/10000 ≤ z) (hr : z ≤ 1/2) :
    0 < slope z := by
  let x:=(z-2979/10000)/(2021/10000)
  have h₁ : 0 ≤ x := div_nonneg (by linarith only [hl]) (by norm_num)
  have h₂ : x≤1 := (div_le_one (by norm_num : (0:ℝ)<2021/10000)).mpr (by linarith only [hr])
  have e : 2979/10000+2021/10000*x=z := by unfold x;ring
  have H := slope1a x h₁ h₂
  rwa [e] at H
theorem slope_pos (k : ℝ) (hl : cutoff ≤ k) (hr : k ≤ 1/2) : 0 < slope k := by
  rcases le_total k (2979/10000) with hx|hx
  · exact slope0 _ hl hx
  exact slope1 _ hx hr

end
end L128.Tariff.Potential

#print axioms L128.Tariff.Potential.room_pos
#print axioms L128.Tariff.Potential.slope_pos
#print axioms L128.Tariff.Potential.long_pos
