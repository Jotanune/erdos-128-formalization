import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
namespace HybridEriksson.ContractionSquare
noncomputable def regionalExample (h : ℝ) : ℝ := ((24726925/27418624 : ℝ) * (1241/10000 : ℝ)*(h+(1/5 : ℝ))^2*(1-h)-4*(1/5 : ℝ)*(1241/10000 : ℝ)*h*(1-h)+8*(1/5 : ℝ)*(489/20000 : ℝ)*((1 : ℝ)+(0 : ℝ)*h)*h^2*(1+h))
private theorem tile0 (h : ℝ) (hl : (0 : ℝ) ≤ h) (hr : h ≤ (1/8 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(0 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/8 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (1227444557/66940000 : ℝ)*(h-(0 : ℝ))^0*((1/8 : ℝ)-h)^4 + (115520084649/2677600000 : ℝ)*(h-(0 : ℝ))^1*((1/8 : ℝ)-h)^3 + (697583701991/21420800000 : ℝ)*(h-(0 : ℝ))^2*((1/8 : ℝ)-h)^2 + (1450715501847/171366400000 : ℝ)*(h-(0 : ℝ))^3*((1/8 : ℝ)-h)^1 + (24214647507/34273280000 : ℝ)*(h-(0 : ℝ))^4*((1/8 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile1 (h : ℝ) (hl : (1/8 : ℝ) ≤ h) (hr : h ≤ (5/32 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/8 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (5/32 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (24214647507/133880000 : ℝ)*(h-(1/8 : ℝ))^0*((5/32 : ℝ)-h)^4 + (970749248853/2677600000 : ℝ)*(h-(1/8 : ℝ))^1*((5/32 : ℝ)-h)^3 + (1980922718473/10710400000 : ℝ)*(h-(1/8 : ℝ))^2*((5/32 : ℝ)-h)^2 + (146366870719/42841600000 : ℝ)*(h-(1/8 : ℝ))^3*((5/32 : ℝ)-h)^1 + (1195355247/8568320000 : ℝ)*(h-(1/8 : ℝ))^4*((5/32 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile2 (h : ℝ) (hl : (5/32 : ℝ) ≤ h) (hr : h ≤ (41/256 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(5/32 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (41/256 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (1195355247/2091875 : ℝ)*(h-(5/32 : ℝ))^0*((41/256 : ℝ)-h)^4 + (68797073741/83675000 : ℝ)*(h-(5/32 : ℝ))^1*((41/256 : ℝ)-h)^3 + (6876498614689/669400000 : ℝ)*(h-(5/32 : ℝ))^2*((41/256 : ℝ)-h)^2 + (108955577664951/5355200000 : ℝ)*(h-(5/32 : ℝ))^3*((41/256 : ℝ)-h)^1 + (55286492034543/5355200000 : ℝ)*(h-(5/32 : ℝ))^4*((41/256 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile3 (h : ℝ) (hl : (41/256 : ℝ) ≤ h) (hr : h ≤ (21/128 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(41/256 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (21/128 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (55286492034543/5355200000 : ℝ)*(h-(41/256 : ℝ))^0*((21/128 : ℝ)-h)^4 + (333336358611393/5355200000 : ℝ)*(h-(41/256 : ℝ))^1*((21/128 : ℝ)-h)^3 + (364077165878419/2677600000 : ℝ)*(h-(41/256 : ℝ))^2*((21/128 : ℝ)-h)^2 + (169336439019147/1338800000 : ℝ)*(h-(41/256 : ℝ))^3*((21/128 : ℝ)-h)^1 + (1136206454483/26776000 : ℝ)*(h-(41/256 : ℝ))^4*((21/128 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile4 (h : ℝ) (hl : (21/128 : ℝ) ≤ h) (hr : h ≤ (11/64 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(21/128 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (11/64 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (1136206454483/428416000 : ℝ)*(h-(21/128 : ℝ))^0*((11/64 : ℝ)-h)^4 + (171525497325753/10710400000 : ℝ)*(h-(21/128 : ℝ))^1*((11/64 : ℝ)-h)^3 + (186963964129073/5355200000 : ℝ)*(h-(21/128 : ℝ))^2*((11/64 : ℝ)-h)^2 + (86700052561563/2677600000 : ℝ)*(h-(21/128 : ℝ))^3*((11/64 : ℝ)-h)^1 + (14499077243973/1338800000 : ℝ)*(h-(21/128 : ℝ))^4*((11/64 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile5 (h : ℝ) (hl : (11/64 : ℝ) ≤ h) (hr : h ≤ (3/16 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(11/64 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (3/16 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (14499077243973/21420800000 : ℝ)*(h-(11/64 : ℝ))^0*((3/16 : ℝ)-h)^4 + (87288874366113/21420800000 : ℝ)*(h-(11/64 : ℝ))^1*((3/16 : ℝ)-h)^3 + (47403415562387/5355200000 : ℝ)*(h-(11/64 : ℝ))^2*((3/16 : ℝ)-h)^2 + (10953575664723/1338800000 : ℝ)*(h-(11/64 : ℝ))^3*((3/16 : ℝ)-h)^1 + (182604204713/66940000 : ℝ)*(h-(11/64 : ℝ))^4*((3/16 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile6 (h : ℝ) (hl : (3/16 : ℝ) ≤ h) (hr : h ≤ (1/4 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(3/16 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/4 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (182604204713/17136640000 : ℝ)*(h-(3/16 : ℝ))^0*((1/4 : ℝ)-h)^4 + (7306844806577/85683200000 : ℝ)*(h-(3/16 : ℝ))^1*((1/4 : ℝ)-h)^3 + (5013233531573/21420800000 : ℝ)*(h-(3/16 : ℝ))^2*((1/4 : ℝ)-h)^2 + (1358601136627/5355200000 : ℝ)*(h-(3/16 : ℝ))^3*((1/4 : ℝ)-h)^1 + (126226685043/1338800000 : ℝ)*(h-(3/16 : ℝ))^4*((1/4 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile7 (h : ℝ) (hl : (1/4 : ℝ) ≤ h) (hr : h ≤ (1/2 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/4 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/2 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (126226685043/342732800000 : ℝ)*(h-(1/4 : ℝ))^0*((1/2 : ℝ)-h)^4 + (1165932564233/342732800000 : ℝ)*(h-(1/4 : ℝ))^1*((1/2 : ℝ)-h)^3 + (1784109619309/171366400000 : ℝ)*(h-(1/4 : ℝ))^2*((1/2 : ℝ)-h)^2 + (1010936945907/85683200000 : ℝ)*(h-(1/4 : ℝ))^3*((1/2 : ℝ)-h)^1 + (7576172121/1713664000 : ℝ)*(h-(1/4 : ℝ))^4*((1/2 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile8 (h : ℝ) (hl : (1/2 : ℝ) ≤ h) (hr : h ≤ (1 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/2 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (7576172121/27418624000 : ℝ)*(h-(1/2 : ℝ))^0*((1 : ℝ)-h)^4 + (1261914690393/685465600000 : ℝ)*(h-(1/2 : ℝ))^1*((1 : ℝ)-h)^3 + (364188683687/85683200000 : ℝ)*(h-(1/2 : ℝ))^2*((1 : ℝ)-h)^2 + (168693271177/42841600000 : ℝ)*(h-(1/2 : ℝ))^3*((1 : ℝ)-h)^1 + (3912/3125 : ℝ)*(h-(1/2 : ℝ))^4*((1 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
theorem regional_example_valid (h : ℝ) (hl : 0 ≤ h) (hr : h ≤ 1) : 0 ≤ regionalExample h := by
  by_cases z0 : h ≤ (1/8 : ℝ)
  · exact tile0 h hl z0
  by_cases z1 : h ≤ (5/32 : ℝ)
  · exact tile1 h (le_of_not_ge z0) z1
  by_cases z2 : h ≤ (41/256 : ℝ)
  · exact tile2 h (le_of_not_ge z1) z2
  by_cases z3 : h ≤ (21/128 : ℝ)
  · exact tile3 h (le_of_not_ge z2) z3
  by_cases z4 : h ≤ (11/64 : ℝ)
  · exact tile4 h (le_of_not_ge z3) z4
  by_cases z5 : h ≤ (3/16 : ℝ)
  · exact tile5 h (le_of_not_ge z4) z5
  by_cases z6 : h ≤ (1/4 : ℝ)
  · exact tile6 h (le_of_not_ge z5) z6
  by_cases z7 : h ≤ (1/2 : ℝ)
  · exact tile7 h (le_of_not_ge z6) z7
  exact tile8 h (le_of_not_ge z7) hr
end HybridEriksson.ContractionSquare
#print axioms HybridEriksson.ContractionSquare.regional_example_valid
