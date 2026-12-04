import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
namespace HybridEriksson.ContractionLinear
noncomputable def regionalExample (h : ℝ) : ℝ := ((80542141/83333120 : ℝ) * (1241/10000 : ℝ)*(h+(1/8 : ℝ))^2*(1-h)-4*(1/8 : ℝ)*(1241/10000 : ℝ)*h*(1-h)+8*(1/8 : ℝ)*(489/20000 : ℝ)*((1/2 : ℝ)+(1/2 : ℝ)*h)*h^2*(1+h))
private theorem tile0 (h : ℝ) (hl : (0 : ℝ) ≤ h) (hr : h ≤ (1/16 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(0 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/16 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (99952796981/813800000 : ℝ)*(h-(0 : ℝ))^0*((1/16 : ℝ)-h)^4 + (4586946100059/13020800000 : ℝ)*(h-(0 : ℝ))^1*((1/16 : ℝ)-h)^3 + (294550680029/813800000 : ℝ)*(h-(0 : ℝ))^2*((1/16 : ℝ)-h)^2 + (8167472020999/52083200000 : ℝ)*(h-(0 : ℝ))^3*((1/16 : ℝ)-h)^1 + (253534121943/10416640000 : ℝ)*(h-(0 : ℝ))^4*((1/16 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile1 (h : ℝ) (hl : (1/16 : ℝ) ≤ h) (hr : h ≤ (3/32 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/16 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (3/32 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (253534121943/651040000 : ℝ)*(h-(1/16 : ℝ))^0*((3/32 : ℝ)-h)^4 + (7044575295581/6510400000 : ℝ)*(h-(1/16 : ℝ))^1*((3/32 : ℝ)-h)^3 + (551928330299/520832000 : ℝ)*(h-(1/16 : ℝ))^2*((3/32 : ℝ)-h)^2 + (11146358013147/26041600000 : ℝ)*(h-(1/16 : ℝ))^3*((3/32 : ℝ)-h)^1 + (1587196161361/26041600000 : ℝ)*(h-(1/16 : ℝ))^4*((3/32 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile2 (h : ℝ) (hl : (3/32 : ℝ) ≤ h) (hr : h ≤ (7/64 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(3/32 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (7/64 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (1587196161361/1627600000 : ℝ)*(h-(3/32 : ℝ))^0*((7/64 : ℝ)-h)^4 + (1579999184637/651040000 : ℝ)*(h-(3/32 : ℝ))^1*((7/64 : ℝ)-h)^3 + (12987787110121/6510400000 : ℝ)*(h-(3/32 : ℝ))^2*((7/64 : ℝ)-h)^2 + (1573143395879/2604160000 : ℝ)*(h-(3/32 : ℝ))^3*((7/64 : ℝ)-h)^1 + (158543268057/2604160000 : ℝ)*(h-(3/32 : ℝ))^4*((7/64 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile3 (h : ℝ) (hl : (7/64 : ℝ) ≤ h) (hr : h ≤ (29/256 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(7/64 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (29/256 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (158543268057/10172500 : ℝ)*(h-(7/64 : ℝ))^0*((29/256 : ℝ)-h)^4 + (1597721965261/40690000 : ℝ)*(h-(7/64 : ℝ))^1*((29/256 : ℝ)-h)^3 + (26897270572067/813800000 : ℝ)*(h-(7/64 : ℝ))^2*((29/256 : ℝ)-h)^2 + (6917031039511/651040000 : ℝ)*(h-(7/64 : ℝ))^3*((29/256 : ℝ)-h)^1 + (4080024146747/3255200000 : ℝ)*(h-(7/64 : ℝ))^4*((29/256 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile4 (h : ℝ) (hl : (29/256 : ℝ) ≤ h) (hr : h ≤ (59/512 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(29/256 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (59/512 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (4080024146747/203450000 : ℝ)*(h-(29/256 : ℝ))^0*((59/512 : ℝ)-h)^4 + (14375134563409/406900000 : ℝ)*(h-(29/256 : ℝ))^1*((59/512 : ℝ)-h)^3 + (16643989434611/813800000 : ℝ)*(h-(29/256 : ℝ))^2*((59/512 : ℝ)-h)^2 + (24560154023419/1627600000 : ℝ)*(h-(29/256 : ℝ))^3*((59/512 : ℝ)-h)^1 + (16132540131267/1627600000 : ℝ)*(h-(29/256 : ℝ))^4*((59/512 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile5 (h : ℝ) (hl : (59/512 : ℝ) ≤ h) (hr : h ≤ (15/128 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(59/512 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (15/128 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (16132540131267/1627600000 : ℝ)*(h-(59/512 : ℝ))^0*((15/128 : ℝ)-h)^4 + (104500167026717/1627600000 : ℝ)*(h-(59/512 : ℝ))^1*((15/128 : ℝ)-h)^3 + (68277004469779/406900000 : ℝ)*(h-(59/512 : ℝ))^2*((15/128 : ℝ)-h)^2 + (18573175821423/101725000 : ℝ)*(h-(59/512 : ℝ))^3*((15/128 : ℝ)-h)^1 + (1756725657133/25431250 : ℝ)*(h-(59/512 : ℝ))^4*((15/128 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile6 (h : ℝ) (hl : (15/128 : ℝ) ≤ h) (hr : h ≤ (1/8 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(15/128 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/8 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (1756725657133/6510400000 : ℝ)*(h-(15/128 : ℝ))^0*((1/8 : ℝ)-h)^4 + (16561337321237/6510400000 : ℝ)*(h-(15/128 : ℝ))^1*((1/8 : ℝ)-h)^3 + (3324263482399/406900000 : ℝ)*(h-(15/128 : ℝ))^2*((1/8 : ℝ)-h)^2 + (9561977108/978125 : ℝ)*(h-(15/128 : ℝ))^3*((1/8 : ℝ)-h)^1 + (49337881184/12715625 : ℝ)*(h-(15/128 : ℝ))^4*((1/8 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile7 (h : ℝ) (hl : (1/8 : ℝ) ≤ h) (hr : h ≤ (1/4 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/8 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/4 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (1541808787/26041600000 : ℝ)*(h-(1/8 : ℝ))^0*((1/4 : ℝ)-h)^4 + (21345073157/13020800000 : ℝ)*(h-(1/8 : ℝ))^1*((1/4 : ℝ)-h)^3 + (1339067583823/104166400000 : ℝ)*(h-(1/8 : ℝ))^2*((1/4 : ℝ)-h)^2 + (2116038240289/104166400000 : ℝ)*(h-(1/8 : ℝ))^3*((1/4 : ℝ)-h)^1 + (471418720407/52083200000 : ℝ)*(h-(1/8 : ℝ))^4*((1/4 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile8 (h : ℝ) (hl : (1/4 : ℝ) ≤ h) (hr : h ≤ (1/2 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/4 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/2 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (471418720407/833331200000 : ℝ)*(h-(1/4 : ℝ))^0*((1/2 : ℝ)-h)^4 + (708197280919/166666240000 : ℝ)*(h-(1/4 : ℝ))^1*((1/2 : ℝ)-h)^3 + (9090401907023/833331200000 : ℝ)*(h-(1/4 : ℝ))^2*((1/2 : ℝ)-h)^2 + (1833191596201/166666240000 : ℝ)*(h-(1/4 : ℝ))^3*((1/2 : ℝ)-h)^1 + (315531123209/83333120000 : ℝ)*(h-(1/4 : ℝ))^4*((1/2 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile9 (h : ℝ) (hl : (1/2 : ℝ) ≤ h) (hr : h ≤ (1 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/2 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (315531123209/1333329920000 : ℝ)*(h-(1/2 : ℝ))^0*((1 : ℝ)-h)^4 + (1953181882307/1333329920000 : ℝ)*(h-(1/2 : ℝ))^1*((1 : ℝ)-h)^3 + (20880585251431/6666649600000 : ℝ)*(h-(1/2 : ℝ))^2*((1 : ℝ)-h)^2 + (17826818311621/6666649600000 : ℝ)*(h-(1/2 : ℝ))^3*((1 : ℝ)-h)^1 + (489/625 : ℝ)*(h-(1/2 : ℝ))^4*((1 : ℝ)-h)^0 := by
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
end HybridEriksson.ContractionLinear
#print axioms HybridEriksson.ContractionLinear.regional_example_valid
