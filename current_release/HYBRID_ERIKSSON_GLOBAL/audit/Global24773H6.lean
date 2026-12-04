import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
namespace HybridEriksson.Global24773H6
noncomputable def regionalExample (h : ℝ) : ℝ := ((1480747023/1493633024 : ℝ) * (37727/125000 : ℝ)*(h+(1/12 : ℝ))^2*(1-h)-4*(1/12 : ℝ)*(37727/125000 : ℝ)*h*(1-h)+8*(1/12 : ℝ)*(24773/1000000 : ℝ)*((1/2 : ℝ)+(1/2 : ℝ)*h)*h^2*(1+h))
private theorem tile0 (h : ℝ) (hl : (0 : ℝ) ≤ h) (hr : h ≤ (1/16 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(0 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/16 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (6207126992969/45582062500 : ℝ)*(h-(0 : ℝ))^0*((1/16 : ℝ)-h)^4 + (718455455621741/2187939000000 : ℝ)*(h-(0 : ℝ))^1*((1/16 : ℝ)-h)^3 + (378899776460897/1458626000000 : ℝ)*(h-(0 : ℝ))^2*((1/16 : ℝ)-h)^2 + (2611279536595981/35007024000000 : ℝ)*(h-(0 : ℝ))^3*((1/16 : ℝ)-h)^1 + (246187737217301/35007024000000 : ℝ)*(h-(0 : ℝ))^4*((1/16 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile1 (h : ℝ) (hl : (1/16 : ℝ) ≤ h) (hr : h ≤ (5/64 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/16 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (5/64 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (246187737217301/136746187500 : ℝ)*(h-(1/16 : ℝ))^0*((5/64 : ℝ)-h)^4 + (770825069250013/182328250000 : ℝ)*(h-(1/16 : ℝ))^1*((5/64 : ℝ)-h)^3 + (2284187389572321/729313000000 : ℝ)*(h-(1/16 : ℝ))^2*((5/64 : ℝ)-h)^2 + (6688562424619349/8751756000000 : ℝ)*(h-(1/16 : ℝ))^3*((5/64 : ℝ)-h)^1 + (521974160928653/8751756000000 : ℝ)*(h-(1/16 : ℝ))^4*((5/64 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile2 (h : ℝ) (hl : (5/64 : ℝ) ≤ h) (hr : h ≤ (41/512 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(5/64 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (41/512 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (8351586574858448/34186546875 : ℝ)*(h-(5/64 : ℝ))^0*((41/512 : ℝ)-h)^4 + (1861924210586486/2629734375 : ℝ)*(h-(5/64 : ℝ))^1*((41/512 : ℝ)-h)^3 + (33499501807156929/45582062500 : ℝ)*(h-(5/64 : ℝ))^2*((41/512 : ℝ)-h)^2 + (117713618969690351/364656500000 : ℝ)*(h-(5/64 : ℝ))^3*((41/512 : ℝ)-h)^1 + (112925047558896143/2187939000000 : ℝ)*(h-(5/64 : ℝ))^4*((41/512 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile3 (h : ℝ) (hl : (41/512 : ℝ) ≤ h) (hr : h ≤ (21/256 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(41/512 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (21/256 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (112925047558896143/2187939000000 : ℝ)*(h-(41/512 : ℝ))^0*((21/256 : ℝ)-h)^4 + (98559333326513519/1093969500000 : ℝ)*(h-(41/512 : ℝ))^1*((21/256 : ℝ)-h)^3 + (6707245437348949/182328250000 : ℝ)*(h-(41/512 : ℝ))^2*((21/256 : ℝ)-h)^2 + (525108995828633/54698475000 : ℝ)*(h-(41/512 : ℝ))^3*((21/256 : ℝ)-h)^1 + (257406789024581/22791031250 : ℝ)*(h-(41/512 : ℝ))^4*((21/256 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile4 (h : ℝ) (hl : (21/256 : ℝ) ≤ h) (hr : h ≤ (11/128 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(21/256 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (11/128 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (257406789024581/364656500000 : ℝ)*(h-(21/256 : ℝ))^0*((11/128 : ℝ)-h)^4 + (15907743830626667/2187939000000 : ℝ)*(h-(21/256 : ℝ))^1*((11/128 : ℝ)-h)^3 + (1024251681329777/28050500000 : ℝ)*(h-(21/256 : ℝ))^2*((11/128 : ℝ)-h)^2 + (2270787873015973/42075750000 : ℝ)*(h-(21/256 : ℝ))^3*((11/128 : ℝ)-h)^1 + (101062806570881/4207575000 : ℝ)*(h-(21/256 : ℝ))^4*((11/128 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile5 (h : ℝ) (hl : (11/128 : ℝ) ≤ h) (hr : h ≤ (3/32 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(11/128 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (3/32 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (101062806570881/67321200000 : ℝ)*(h-(11/128 : ℝ))^0*((3/32 : ℝ)-h)^4 + (3792980521236887/336606000000 : ℝ)*(h-(11/128 : ℝ))^1*((3/32 : ℝ)-h)^3 + (826885163415287/28050500000 : ℝ)*(h-(11/128 : ℝ))^2*((3/32 : ℝ)-h)^2 + (8511344268719953/273492375000 : ℝ)*(h-(11/128 : ℝ))^3*((3/32 : ℝ)-h)^1 + (52007420094009/4558206250 : ℝ)*(h-(11/128 : ℝ))^4*((3/32 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile6 (h : ℝ) (hl : (3/32 : ℝ) ≤ h) (hr : h ≤ (1/8 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(3/32 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/8 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (52007420094009/1166900800000 : ℝ)*(h-(3/32 : ℝ))^0*((1/8 : ℝ)-h)^4 + (7090881759482747/17503512000000 : ℝ)*(h-(3/32 : ℝ))^1*((1/8 : ℝ)-h)^3 + (1799587712826429/1458626000000 : ℝ)*(h-(3/32 : ℝ))^2*((1/8 : ℝ)-h)^2 + (1555081094184589/1093969500000 : ℝ)*(h-(3/32 : ℝ))^3*((1/8 : ℝ)-h)^1 + (29991124841489/54698475000 : ℝ)*(h-(3/32 : ℝ))^4*((1/8 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile7 (h : ℝ) (hl : (1/8 : ℝ) ≤ h) (hr : h ≤ (1/4 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/8 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/4 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (29991124841489/14002809600000 : ℝ)*(h-(1/8 : ℝ))^0*((1/4 : ℝ)-h)^4 + (1444031389964311/70014048000000 : ℝ)*(h-(1/8 : ℝ))^1*((1/4 : ℝ)-h)^3 + (58537055856759/897616000000 : ℝ)*(h-(1/8 : ℝ))^2*((1/4 : ℝ)-h)^2 + (54619579845713/729313000000 : ℝ)*(h-(1/8 : ℝ))^3*((1/4 : ℝ)-h)^1 + (3081630041857/109396950000 : ℝ)*(h-(1/8 : ℝ))^4*((1/4 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile8 (h : ℝ) (hl : (1/4 : ℝ) ≤ h) (hr : h ≤ (1/2 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/4 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/2 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (3081630041857/1750351200000 : ℝ)*(h-(1/4 : ℝ))^0*((1/2 : ℝ)-h)^4 + (68645621828567/5834504000000 : ℝ)*(h-(1/4 : ℝ))^1*((1/2 : ℝ)-h)^3 + (1265919237520611/46676032000000 : ℝ)*(h-(1/4 : ℝ))^2*((1/2 : ℝ)-h)^2 + (3485435502139751/140028096000000 : ℝ)*(h-(1/4 : ℝ))^3*((1/2 : ℝ)-h)^1 + (544899307727851/70014048000000 : ℝ)*(h-(1/4 : ℝ))^4*((1/2 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile9 (h : ℝ) (hl : (1/2 : ℝ) ≤ h) (hr : h ≤ (1 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/2 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (544899307727851/1120224768000000 : ℝ)*(h-(1/2 : ℝ))^0*((1 : ℝ)-h)^4 + (3053356190594461/1120224768000000 : ℝ)*(h-(1/2 : ℝ))^1*((1 : ℝ)-h)^3 + (144901500594099/28723712000000 : ℝ)*(h-(1/2 : ℝ))^2*((1 : ℝ)-h)^2 + (19105023241201/5744742400000 : ℝ)*(h-(1/2 : ℝ))^3*((1 : ℝ)-h)^1 + (24773/46875 : ℝ)*(h-(1/2 : ℝ))^4*((1 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
theorem regional_example_valid (h : ℝ) (hl : 0 ≤ h) (hr : h ≤ 1) : 0 ≤ regionalExample h := by
  by_cases z0 : h ≤ (1/16 : ℝ)
  · exact tile0 h hl z0
  by_cases z1 : h ≤ (5/64 : ℝ)
  · exact tile1 h (le_of_not_ge z0) z1
  by_cases z2 : h ≤ (41/512 : ℝ)
  · exact tile2 h (le_of_not_ge z1) z2
  by_cases z3 : h ≤ (21/256 : ℝ)
  · exact tile3 h (le_of_not_ge z2) z3
  by_cases z4 : h ≤ (11/128 : ℝ)
  · exact tile4 h (le_of_not_ge z3) z4
  by_cases z5 : h ≤ (3/32 : ℝ)
  · exact tile5 h (le_of_not_ge z4) z5
  by_cases z6 : h ≤ (1/8 : ℝ)
  · exact tile6 h (le_of_not_ge z5) z6
  by_cases z7 : h ≤ (1/4 : ℝ)
  · exact tile7 h (le_of_not_ge z6) z7
  by_cases z8 : h ≤ (1/2 : ℝ)
  · exact tile8 h (le_of_not_ge z7) z8
  exact tile9 h (le_of_not_ge z8) hr
end HybridEriksson.Global24773H6
#print axioms HybridEriksson.Global24773H6.regional_example_valid
