import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
namespace HybridEriksson.Tight488999Square
noncomputable def regionalExample (h : ℝ) : ℝ := ((6181751175/6854675456 : ℝ) * (310251/2500000 : ℝ)*(h+(1/5 : ℝ))^2*(1-h)-4*(1/5 : ℝ)*(310251/2500000 : ℝ)*h*(1-h)+8*(1/5 : ℝ)*(488999/20000000 : ℝ)*((1 : ℝ)+(0 : ℝ)*h)*h^2*(1+h))
private theorem tile0 (h : ℝ) (hl : (0 : ℝ) ≤ h) (hr : h ≤ (1/8 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(0 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/8 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (76715779351797/4183761875000 : ℝ)*(h-(0 : ℝ))^0*((1/8 : ℝ)-h)^4 + (7220055107520561/167350475000000 : ℝ)*(h-(0 : ℝ))^1*((1/8 : ℝ)-h)^3 + (43599318779334367/1338803800000000 : ℝ)*(h-(0 : ℝ))^2*((1/8 : ℝ)-h)^2 + (90670557412137359/10710430400000000 : ℝ)*(h-(0 : ℝ))^3*((1/8 : ℝ)-h)^1 + (7567138918178007/10710430400000000 : ℝ)*(h-(0 : ℝ))^4*((1/8 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile1 (h : ℝ) (hl : (1/8 : ℝ) ≤ h) (hr : h ≤ (5/32 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/8 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (5/32 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (7567138918178007/41837618750000 : ℝ)*(h-(1/8 : ℝ))^0*((5/32 : ℝ)-h)^4 + (60672220951422781/167350475000000 : ℝ)*(h-(1/8 : ℝ))^1*((5/32 : ℝ)-h)^3 + (123807026779315601/669401900000000 : ℝ)*(h-(1/8 : ℝ))^2*((5/32 : ℝ)-h)^2 + (9139628644135031/2677607600000000 : ℝ)*(h-(1/8 : ℝ))^3*((5/32 : ℝ)-h)^1 + (14806639449787/107104304000000 : ℝ)*(h-(1/8 : ℝ))^4*((5/32 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile2 (h : ℝ) (hl : (5/32 : ℝ) ≤ h) (hr : h ≤ (41/256 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(5/32 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (41/256 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (59226557799148/104594046875 : ℝ)*(h-(5/32 : ℝ))^0*((41/256 : ℝ)-h)^4 + (4186346860673269/5229702343750 : ℝ)*(h-(5/32 : ℝ))^1*((41/256 : ℝ)-h)^3 + (428358803040528617/41837618750000 : ℝ)*(h-(5/32 : ℝ))^2*((41/256 : ℝ)-h)^2 + (6801824648252618543/334700950000000 : ℝ)*(h-(5/32 : ℝ))^3*((41/256 : ℝ)-h)^1 + (3453355438054205223/334700950000000 : ℝ)*(h-(5/32 : ℝ))^4*((41/256 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile3 (h : ℝ) (hl : (41/256 : ℝ) ≤ h) (hr : h ≤ (21/128 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(41/256 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (21/128 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (3453355438054205223/334700950000000 : ℝ)*(h-(41/256 : ℝ))^0*((21/128 : ℝ)-h)^4 + (20825018856181023241/334700950000000 : ℝ)*(h-(41/256 : ℝ))^1*((21/128 : ℝ)-h)^3 + (4549645304810944303/33470095000000 : ℝ)*(h-(41/256 : ℝ))^2*((21/128 : ℝ)-h)^2 + (10581258434229242787/83675237500000 : ℝ)*(h-(41/256 : ℝ))^3*((21/128 : ℝ)-h)^1 + (1775030513366793267/41837618750000 : ℝ)*(h-(41/256 : ℝ))^4*((21/128 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile4 (h : ℝ) (hl : (21/128 : ℝ) ≤ h) (hr : h ≤ (11/64 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(21/128 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (11/64 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (1775030513366793267/669401900000000 : ℝ)*(h-(21/128 : ℝ))^0*((11/64 : ℝ)-h)^4 + (10719107726172276417/669401900000000 : ℝ)*(h-(21/128 : ℝ))^1*((11/64 : ℝ)-h)^3 + (467370966755967457/13388038000000 : ℝ)*(h-(21/128 : ℝ))^2*((11/64 : ℝ)-h)^2 + (5418414501892855859/167350475000000 : ℝ)*(h-(21/128 : ℝ))^3*((11/64 : ℝ)-h)^1 + (906148360322316717/83675237500000 : ℝ)*(h-(21/128 : ℝ))^4*((11/64 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile5 (h : ℝ) (hl : (11/64 : ℝ) ≤ h) (hr : h ≤ (3/16 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(11/64 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (3/16 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (906148360322316717/1338803800000000 : ℝ)*(h-(11/64 : ℝ))^0*((3/16 : ℝ)-h)^4 + (1091073164394988949/267760760000000 : ℝ)*(h-(11/64 : ℝ))^1*((3/16 : ℝ)-h)^3 + (2962638777317146603/334700950000000 : ℝ)*(h-(11/64 : ℝ))^2*((3/16 : ℝ)-h)^2 + (684585540682871211/83675237500000 : ℝ)*(h-(11/64 : ℝ))^3*((3/16 : ℝ)-h)^1 + (57062984426718453/20918809375000 : ℝ)*(h-(11/64 : ℝ))^4*((3/16 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile6 (h : ℝ) (hl : (3/16 : ℝ) ≤ h) (hr : h ≤ (1/4 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(3/16 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/4 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (57062984426718453/5355215200000000 : ℝ)*(h-(3/16 : ℝ))^0*((1/4 : ℝ)-h)^4 + (456674147851497849/5355215200000000 : ℝ)*(h-(3/16 : ℝ))^1*((1/4 : ℝ)-h)^3 + (313325832770461597/1338803800000000 : ℝ)*(h-(3/16 : ℝ))^2*((1/4 : ℝ)-h)^2 + (16982482666755087/66940190000000 : ℝ)*(h-(3/16 : ℝ))^3*((1/4 : ℝ)-h)^1 + (7889163213802187/83675237500000 : ℝ)*(h-(3/16 : ℝ))^4*((1/4 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile7 (h : ℝ) (hl : (1/4 : ℝ) ≤ h) (hr : h ≤ (1/2 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/4 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/2 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (7889163213802187/21420860800000000 : ℝ)*(h-(1/4 : ℝ))^0*((1/2 : ℝ)-h)^4 + (14574170188453661/4284172160000000 : ℝ)*(h-(1/4 : ℝ))^1*((1/2 : ℝ)-h)^3 + (111507057417079061/10710430400000000 : ℝ)*(h-(1/4 : ℝ))^2*((1/2 : ℝ)-h)^2 + (63183696680263499/5355215200000000 : ℝ)*(h-(1/4 : ℝ))^3*((1/2 : ℝ)-h)^1 + (11837794951920249/2677607600000000 : ℝ)*(h-(1/4 : ℝ))^4*((1/2 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile8 (h : ℝ) (hl : (1/2 : ℝ) ≤ h) (hr : h ≤ (1 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/2 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (11837794951920249/42841721600000000 : ℝ)*(h-(1/2 : ℝ))^0*((1 : ℝ)-h)^4 + (78869842742779489/42841721600000000 : ℝ)*(h-(1/2 : ℝ))^1*((1 : ℝ)-h)^3 + (22761839337300127/5355215200000000 : ℝ)*(h-(1/2 : ℝ))^2*((1 : ℝ)-h)^2 + (2108669225005981/535521520000000 : ℝ)*(h-(1/2 : ℝ))^3*((1 : ℝ)-h)^1 + (488999/390625 : ℝ)*(h-(1/2 : ℝ))^4*((1 : ℝ)-h)^0 := by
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
end HybridEriksson.Tight488999Square
#print axioms HybridEriksson.Tight488999Square.regional_example_valid
