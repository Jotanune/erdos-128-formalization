import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
namespace HybridEriksson.Tight488999Linear
noncomputable def regionalExample (h : ℝ) : ℝ := ((20135600151/20833344512 : ℝ) * (310251/2500000 : ℝ)*(h+(1/8 : ℝ))^2*(1-h)-4*(1/8 : ℝ)*(310251/2500000 : ℝ)*h*(1-h)+8*(1/8 : ℝ)*(488999/20000000 : ℝ)*((1/2 : ℝ)+(1/2 : ℝ)*h)*h^2*(1+h))
private theorem tile0 (h : ℝ) (hl : (0 : ℝ) ≤ h) (hr : h ≤ (1/16 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(0 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/16 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (6247090082447901/50862657500000 : ℝ)*(h-(0 : ℝ))^0*((1/16 : ℝ)-h)^4 + (57337201106244759/162760504000000 : ℝ)*(h-(0 : ℝ))^1*((1/16 : ℝ)-h)^3 + (18409540126291093/50862657500000 : ℝ)*(h-(0 : ℝ))^2*((1/16 : ℝ)-h)^2 + (102094095278783411/651042016000000 : ℝ)*(h-(0 : ℝ))^3*((1/16 : ℝ)-h)^1 + (79229960021364367/3255210080000000 : ℝ)*(h-(0 : ℝ))^4*((1/16 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile1 (h : ℝ) (hl : (1/16 : ℝ) ≤ h) (hr : h ≤ (3/32 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/16 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (3/32 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (79229960021364367/203450630000000 : ℝ)*(h-(1/16 : ℝ))^0*((3/32 : ℝ)-h)^4 + (10239280089824543/9462820000000 : ℝ)*(h-(1/16 : ℝ))^1*((3/32 : ℝ)-h)^3 + (34495764867642091/32552100800000 : ℝ)*(h-(1/16 : ℝ))^2*((3/32 : ℝ)-h)^2 + (696652206042475683/1627605040000000 : ℝ)*(h-(1/16 : ℝ))^3*((3/32 : ℝ)-h)^1 + (99200355370201467/1627605040000000 : ℝ)*(h-(1/16 : ℝ))^4*((3/32 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile2 (h : ℝ) (hl : (3/32 : ℝ) ≤ h) (hr : h ≤ (7/64 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(3/32 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (7/64 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (99200355370201467/101725315000000 : ℝ)*(h-(3/32 : ℝ))^0*((7/64 : ℝ)-h)^4 + (493752058399941921/203450630000000 : ℝ)*(h-(3/32 : ℝ))^1*((7/64 : ℝ)-h)^3 + (811737578990702621/406901260000000 : ℝ)*(h-(3/32 : ℝ))^2*((7/64 : ℝ)-h)^2 + (491602101677720899/813802520000000 : ℝ)*(h-(3/32 : ℝ))^3*((7/64 : ℝ)-h)^1 + (24771141524966771/406901260000000 : ℝ)*(h-(3/32 : ℝ))^4*((7/64 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile3 (h : ℝ) (hl : (7/64 : ℝ) ≤ h) (hr : h ≤ (29/256 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(7/64 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (29/256 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (24771141524966771/1589458046875 : ℝ)*(h-(7/64 : ℝ))^0*((29/256 : ℝ)-h)^4 + (499243559320949941/12715664375000 : ℝ)*(h-(7/64 : ℝ))^1*((29/256 : ℝ)-h)^3 + (1680786090305623057/50862657500000 : ℝ)*(h-(7/64 : ℝ))^2*((29/256 : ℝ)-h)^2 + (2160727245351988311/203450630000000 : ℝ)*(h-(7/64 : ℝ))^3*((29/256 : ℝ)-h)^1 + (1019104820991255741/813802520000000 : ℝ)*(h-(7/64 : ℝ))^4*((29/256 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile4 (h : ℝ) (hl : (29/256 : ℝ) ≤ h) (hr : h ≤ (59/512 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(29/256 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (59/512 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (1019104820991255741/50862657500000 : ℝ)*(h-(29/256 : ℝ))^0*((59/512 : ℝ)-h)^4 + (56036701101361182/1589458046875 : ℝ)*(h-(29/256 : ℝ))^1*((59/512 : ℝ)-h)^3 + (413805694574619973/20345063000000 : ℝ)*(h-(29/256 : ℝ))^2*((59/512 : ℝ)-h)^2 + (763581880229987461/50862657500000 : ℝ)*(h-(29/256 : ℝ))^3*((59/512 : ℝ)-h)^1 + (8050206077447295721/813802520000000 : ℝ)*(h-(29/256 : ℝ))^4*((59/512 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile5 (h : ℝ) (hl : (59/512 : ℝ) ≤ h) (hr : h ≤ (15/128 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(59/512 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (15/128 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (8050206077447295721/813802520000000 : ℝ)*(h-(59/512 : ℝ))^0*((15/128 : ℝ)-h)^4 + (6523042316987320799/101725315000000 : ℝ)*(h-(59/512 : ℝ))^1*((15/128 : ℝ)-h)^3 + (2132083017806892187/12715664375000 : ℝ)*(h-(59/512 : ℝ))^2*((15/128 : ℝ)-h)^2 + (1160289012829672977/6357832187500 : ℝ)*(h-(59/512 : ℝ))^3*((15/128 : ℝ)-h)^1 + (219522745741108491/3178916093750 : ℝ)*(h-(59/512 : ℝ))^4*((15/128 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile6 (h : ℝ) (hl : (15/128 : ℝ) ≤ h) (hr : h ≤ (1/8 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(15/128 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/8 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (219522745741108491/813802520000000 : ℝ)*(h-(15/128 : ℝ))^0*((1/8 : ℝ)-h)^4 + (1034938444581411933/406901260000000 : ℝ)*(h-(15/128 : ℝ))^1*((1/8 : ℝ)-h)^3 + (207752298359489159/25431328750000 : ℝ)*(h-(15/128 : ℝ))^2*((1/8 : ℝ)-h)^2 + (15537611375789736/1589458046875 : ℝ)*(h-(15/128 : ℝ))^3*((1/8 : ℝ)-h)^1 + (6167085095777088/1589458046875 : ℝ)*(h-(15/128 : ℝ))^4*((1/8 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile7 (h : ℝ) (hl : (1/8 : ℝ) ≤ h) (hr : h ≤ (1/4 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/8 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/4 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (96360704621517/1627605040000000 : ℝ)*(h-(1/8 : ℝ))^0*((1/4 : ℝ)-h)^4 + (1334062535157861/813802520000000 : ℝ)*(h-(1/8 : ℝ))^1*((1/4 : ℝ)-h)^3 + (16738393089810907/1302084032000000 : ℝ)*(h-(1/8 : ℝ))^2*((1/4 : ℝ)-h)^2 + (132252905719726697/6510420160000000 : ℝ)*(h-(1/8 : ℝ))^3*((1/4 : ℝ)-h)^1 + (29463793728572239/3255210080000000 : ℝ)*(h-(1/8 : ℝ))^4*((1/4 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile8 (h : ℝ) (hl : (1/4 : ℝ) ≤ h) (hr : h ≤ (1/2 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/4 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/2 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (29463793728572239/52083361280000000 : ℝ)*(h-(1/4 : ℝ))^0*((1/2 : ℝ)-h)^4 + (221312619023140171/52083361280000000 : ℝ)*(h-(1/4 : ℝ))^1*((1/2 : ℝ)-h)^3 + (568152640763469703/52083361280000000 : ℝ)*(h-(1/4 : ℝ))^2*((1/2 : ℝ)-h)^2 + (572874852516783861/52083361280000000 : ℝ)*(h-(1/4 : ℝ))^3*((1/2 : ℝ)-h)^1 + (98603877418723029/26041680640000000 : ℝ)*(h-(1/4 : ℝ))^4*((1/2 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile9 (h : ℝ) (hl : (1/2 : ℝ) ≤ h) (hr : h ≤ (1 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/2 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (98603877418723029/416666890240000000 : ℝ)*(h-(1/2 : ℝ))^0*((1 : ℝ)-h)^4 + (610371676507892487/416666890240000000 : ℝ)*(h-(1/2 : ℝ))^1*((1 : ℝ)-h)^3 + (1305040989486928223/416666890240000000 : ℝ)*(h-(1/2 : ℝ))^2*((1 : ℝ)-h)^2 + (1114178956337998637/416666890240000000 : ℝ)*(h-(1/2 : ℝ))^3*((1 : ℝ)-h)^1 + (488999/625000 : ℝ)*(h-(1/2 : ℝ))^4*((1 : ℝ)-h)^0 := by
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
end HybridEriksson.Tight488999Linear
#print axioms HybridEriksson.Tight488999Linear.regional_example_valid
