import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
namespace HybridEriksson.Tight4889Linear
noncomputable def regionalExample (h : ℝ) : ℝ := ((402840507/416794624 : ℝ) * (6207/50000 : ℝ)*(h+(1/8 : ℝ))^2*(1-h)-4*(1/8 : ℝ)*(6207/50000 : ℝ)*h*(1-h)+8*(1/8 : ℝ)*(4889/200000 : ℝ)*((1/2 : ℝ)+(1/2 : ℝ)*h)*h^2*(1+h))
private theorem tile0 (h : ℝ) (hl : (0 : ℝ) ≤ h) (hr : h ≤ (1/16 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(0 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/16 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (2500431026949/20351300000 : ℝ)*(h-(0 : ℝ))^0*((1/16 : ℝ)-h)^4 + (22949727146319/65124160000 : ℝ)*(h-(0 : ℝ))^1*((1/16 : ℝ)-h)^3 + (7368672788077/20351300000 : ℝ)*(h-(0 : ℝ))^2*((1/16 : ℝ)-h)^2 + (40865165439179/260496640000 : ℝ)*(h-(0 : ℝ))^3*((1/16 : ℝ)-h)^1 + (31713645561523/1302483200000 : ℝ)*(h-(0 : ℝ))^4*((1/16 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile1 (h : ℝ) (hl : (1/16 : ℝ) ≤ h) (hr : h ≤ (3/32 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/16 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (3/32 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (31713645561523/81405200000 : ℝ)*(h-(1/16 : ℝ))^0*((3/32 : ℝ)-h)^4 + (176237919542381/162810400000 : ℝ)*(h-(1/16 : ℝ))^1*((3/32 : ℝ)-h)^3 + (69039894799223/65124160000 : ℝ)*(h-(1/16 : ℝ))^2*((3/32 : ℝ)-h)^2 + (278852194050507/651241600000 : ℝ)*(h-(1/16 : ℝ))^3*((3/32 : ℝ)-h)^1 + (39703719536073/651241600000 : ℝ)*(h-(1/16 : ℝ))^4*((3/32 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile2 (h : ℝ) (hl : (3/32 : ℝ) ≤ h) (hr : h ≤ (7/64 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(3/32 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (7/64 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (39703719536073/40702600000 : ℝ)*(h-(3/32 : ℝ))^0*((7/64 : ℝ)-h)^4 + (197592440382369/81405200000 : ℝ)*(h-(3/32 : ℝ))^1*((7/64 : ℝ)-h)^3 + (324730056485609/162810400000 : ℝ)*(h-(3/32 : ℝ))^2*((7/64 : ℝ)-h)^2 + (196434480316051/325620800000 : ℝ)*(h-(3/32 : ℝ))^3*((7/64 : ℝ)-h)^1 + (19718352485953/325620800000 : ℝ)*(h-(3/32 : ℝ))^4*((7/64 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile3 (h : ℝ) (hl : (7/64 : ℝ) ≤ h) (hr : h ≤ (29/256 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(7/64 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (29/256 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (19718352485953/1271956250 : ℝ)*(h-(7/64 : ℝ))^0*((29/256 : ℝ)-h)^4 + (197932569403009/5087825000 : ℝ)*(h-(7/64 : ℝ))^1*((29/256 : ℝ)-h)^3 + (660695781123403/20351300000 : ℝ)*(h-(7/64 : ℝ))^2*((29/256 : ℝ)-h)^2 + (830821587455379/81405200000 : ℝ)*(h-(7/64 : ℝ))^3*((29/256 : ℝ)-h)^1 + (11623251160497/10175650000 : ℝ)*(h-(7/64 : ℝ))^4*((29/256 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile4 (h : ℝ) (hl : (29/256 : ℝ) ≤ h) (hr : h ≤ (59/512 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(29/256 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (59/512 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (11623251160497/635978125 : ℝ)*(h-(29/256 : ℝ))^0*((59/512 : ℝ)-h)^4 + (285010523952333/10175650000 : ℝ)*(h-(29/256 : ℝ))^1*((59/512 : ℝ)-h)^3 + (37326667745981/4070260000 : ℝ)*(h-(29/256 : ℝ))^2*((59/512 : ℝ)-h)^2 + (300083777887703/40702600000 : ℝ)*(h-(29/256 : ℝ))^3*((59/512 : ℝ)-h)^1 + (645943238905891/81405200000 : ℝ)*(h-(29/256 : ℝ))^4*((59/512 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile5 (h : ℝ) (hl : (59/512 : ℝ) ≤ h) (hr : h ≤ (15/128 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(59/512 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (15/128 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (645943238905891/81405200000 : ℝ)*(h-(59/512 : ℝ))^0*((15/128 : ℝ)-h)^4 + (2283689177735861/40702600000 : ℝ)*(h-(59/512 : ℝ))^1*((15/128 : ℝ)-h)^3 + (1581020719251071/10175650000 : ℝ)*(h-(59/512 : ℝ))^2*((15/128 : ℝ)-h)^2 + (442944443866983/2543912500 : ℝ)*(h-(59/512 : ℝ))^3*((15/128 : ℝ)-h)^1 + (376624209159/5628125 : ℝ)*(h-(59/512 : ℝ))^4*((15/128 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile6 (h : ℝ) (hl : (15/128 : ℝ) ≤ h) (hr : h ≤ (1/8 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(15/128 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/8 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (376624209159/1440800000 : ℝ)*(h-(15/128 : ℝ))^0*((1/8 : ℝ)-h)^4 + (408226268832357/162810400000 : ℝ)*(h-(15/128 : ℝ))^1*((1/8 : ℝ)-h)^3 + (82539650405711/10175650000 : ℝ)*(h-(15/128 : ℝ))^2*((1/8 : ℝ)-h)^2 + (6191220868104/635978125 : ℝ)*(h-(15/128 : ℝ))^3*((1/8 : ℝ)-h)^1 + (2460890073792/635978125 : ℝ)*(h-(15/128 : ℝ))^4*((1/8 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile7 (h : ℝ) (hl : (1/8 : ℝ) ≤ h) (hr : h ≤ (1/4 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/8 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/4 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (38451407403/651241600000 : ℝ)*(h-(1/8 : ℝ))^0*((1/4 : ℝ)-h)^4 + (533445243189/325620800000 : ℝ)*(h-(1/8 : ℝ))^1*((1/4 : ℝ)-h)^3 + (6697269575923/520993280000 : ℝ)*(h-(1/8 : ℝ))^2*((1/4 : ℝ)-h)^2 + (52921585450673/2604966400000 : ℝ)*(h-(1/8 : ℝ))^3*((1/4 : ℝ)-h)^1 + (11790416544391/1302483200000 : ℝ)*(h-(1/8 : ℝ))^4*((1/4 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile8 (h : ℝ) (hl : (1/4 : ℝ) ≤ h) (hr : h ≤ (1/2 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/4 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/2 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (11790416544391/20839731200000 : ℝ)*(h-(1/4 : ℝ))^0*((1/2 : ℝ)-h)^4 + (88563413082019/20839731200000 : ℝ)*(h-(1/4 : ℝ))^1*((1/2 : ℝ)-h)^3 + (227360920100287/20839731200000 : ℝ)*(h-(1/4 : ℝ))^2*((1/2 : ℝ)-h)^2 + (229248106399389/20839731200000 : ℝ)*(h-(1/4 : ℝ))^3*((1/2 : ℝ)-h)^1 + (39457448225661/10419865600000 : ℝ)*(h-(1/4 : ℝ))^4*((1/2 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile9 (h : ℝ) (hl : (1/2 : ℝ) ≤ h) (hr : h ≤ (1 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/2 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (39457448225661/166717849600000 : ℝ)*(h-(1/2 : ℝ))^0*((1 : ℝ)-h)^4 + (244241272308543/166717849600000 : ℝ)*(h-(1/2 : ℝ))^1*((1 : ℝ)-h)^3 + (522191086791767/166717849600000 : ℝ)*(h-(1/2 : ℝ))^2*((1 : ℝ)-h)^2 + (445782924463253/166717849600000 : ℝ)*(h-(1/2 : ℝ))^3*((1 : ℝ)-h)^1 + (4889/6250 : ℝ)*(h-(1/2 : ℝ))^4*((1 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
theorem regional_example_valid (h : ℝ) (hl : 0 ≤ h) (hr : h ≤ 1) : 0 ≤ regionalExample h := by
  by_cases z0 : h ≤ (1/16 : ℝ)
  · exact tile0 h hl z0
  by_cases z1 : h ≤ (3/32 : ℝ)
  · exact tile1 h (le_of_not_ge z0) z1
  by_cases z2 : h ≤ (7/64 : ℝ)
  · exact tile2 h (le_of_not_ge z1) z2
  by_cases z3 : h ≤ (29/256 : ℝ)
  · exact tile3 h (le_of_not_ge z2) z3
  by_cases z4 : h ≤ (59/512 : ℝ)
  · exact tile4 h (le_of_not_ge z3) z4
  by_cases z5 : h ≤ (15/128 : ℝ)
  · exact tile5 h (le_of_not_ge z4) z5
  by_cases z6 : h ≤ (1/8 : ℝ)
  · exact tile6 h (le_of_not_ge z5) z6
  by_cases z7 : h ≤ (1/4 : ℝ)
  · exact tile7 h (le_of_not_ge z6) z7
  by_cases z8 : h ≤ (1/2 : ℝ)
  · exact tile8 h (le_of_not_ge z7) z8
  exact tile9 h (le_of_not_ge z8) hr
end HybridEriksson.Tight4889Linear
#print axioms HybridEriksson.Tight4889Linear.regional_example_valid
