import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
namespace HybridEriksson.Tight4889Square
noncomputable def regionalExample (h : ℝ) : ℝ := ((1978822635/2194112512 : ℝ) * (6207/50000 : ℝ)*(h+(1/5 : ℝ))^2*(1-h)-4*(1/5 : ℝ)*(6207/50000 : ℝ)*h*(1-h)+8*(1/5 : ℝ)*(4889/200000 : ℝ)*((1 : ℝ)+(0 : ℝ)*h)*h^2*(1+h))
private theorem tile0 (h : ℝ) (hl : (0 : ℝ) ≤ h) (hr : h ≤ (1/8 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(0 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/8 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (2456510419089/133918000000 : ℝ)*(h-(0 : ℝ))^0*((1/8 : ℝ)-h)^4 + (46241501734713/1071344000000 : ℝ)*(h-(0 : ℝ))^1*((1/8 : ℝ)-h)^3 + (279273154579543/8570752000000 : ℝ)*(h-(0 : ℝ))^2*((1/8 : ℝ)-h)^2 + (23239070006687/2742640640000 : ℝ)*(h-(0 : ℝ))^3*((1/8 : ℝ)-h)^1 + (9702857995779/13713203200000 : ℝ)*(h-(0 : ℝ))^4*((1/8 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile1 (h : ℝ) (hl : (1/8 : ℝ) ≤ h) (hr : h ≤ (5/32 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/8 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (5/32 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (9702857995779/53567200000 : ℝ)*(h-(1/8 : ℝ))^0*((5/32 : ℝ)-h)^4 + (15572361976429/42853760000 : ℝ)*(h-(1/8 : ℝ))^1*((5/32 : ℝ)-h)^3 + (796677480962969/4285376000000 : ℝ)*(h-(1/8 : ℝ))^2*((5/32 : ℝ)-h)^2 + (66284982251183/17141504000000 : ℝ)*(h-(1/8 : ℝ))^3*((5/32 : ℝ)-h)^1 + (3605290321627/17141504000000 : ℝ)*(h-(1/8 : ℝ))^4*((5/32 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile2 (h : ℝ) (hl : (5/32 : ℝ) ≤ h) (hr : h ≤ (21/128 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(5/32 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (21/128 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (3605290321627/66959000000 : ℝ)*(h-(5/32 : ℝ))^0*((21/128 : ℝ)-h)^4 + (5820824181357/267836000000 : ℝ)*(h-(5/32 : ℝ))^1*((21/128 : ℝ)-h)^3 + (2733228738328181/1071344000000 : ℝ)*(h-(5/32 : ℝ))^2*((21/128 : ℝ)-h)^2 + (4493885187984387/857075200000 : ℝ)*(h-(5/32 : ℝ))^3*((21/128 : ℝ)-h)^1 + (2279781118585359/857075200000 : ℝ)*(h-(5/32 : ℝ))^4*((21/128 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile3 (h : ℝ) (hl : (21/128 : ℝ) ≤ h) (hr : h ≤ (11/64 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(21/128 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (11/64 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (2279781118585359/857075200000 : ℝ)*(h-(21/128 : ℝ))^0*((11/64 : ℝ)-h)^4 + (2748872752139697/171415040000 : ℝ)*(h-(21/128 : ℝ))^1*((11/64 : ℝ)-h)^3 + (74845046772012097/2142688000000 : ℝ)*(h-(21/128 : ℝ))^2*((11/64 : ℝ)-h)^2 + (34692598580235851/1071344000000 : ℝ)*(h-(21/128 : ℝ))^3*((11/64 : ℝ)-h)^1 + (1160080349687121/107134400000 : ℝ)*(h-(21/128 : ℝ))^4*((11/64 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile4 (h : ℝ) (hl : (11/64 : ℝ) ≤ h) (hr : h ≤ (3/16 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(11/64 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (3/16 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (1160080349687121/1714150400000 : ℝ)*(h-(11/64 : ℝ))^0*((3/16 : ℝ)-h)^4 + (34912222400991409/8570752000000 : ℝ)*(h-(11/64 : ℝ))^1*((3/16 : ℝ)-h)^3 + (18958338491353027/2142688000000 : ℝ)*(h-(11/64 : ℝ))^2*((3/16 : ℝ)-h)^2 + (876146112415719/107134400000 : ℝ)*(h-(11/64 : ℝ))^3*((3/16 : ℝ)-h)^1 + (365158682506269/133918000000 : ℝ)*(h-(11/64 : ℝ))^4*((3/16 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile5 (h : ℝ) (hl : (3/16 : ℝ) ≤ h) (hr : h ≤ (1/4 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(3/16 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/4 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (365158682506269/34283008000000 : ℝ)*(h-(3/16 : ℝ))^0*((1/4 : ℝ)-h)^4 + (584488617609357/6856601600000 : ℝ)*(h-(3/16 : ℝ))^1*((1/4 : ℝ)-h)^3 + (2005295609028613/8570752000000 : ℝ)*(h-(3/16 : ℝ))^2*((1/4 : ℝ)-h)^2 + (543481975611171/2142688000000 : ℝ)*(h-(3/16 : ℝ))^3*((1/4 : ℝ)-h)^1 + (2019883487003/21426880000 : ℝ)*(h-(3/16 : ℝ))^4*((1/4 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile6 (h : ℝ) (hl : (1/4 : ℝ) ≤ h) (hr : h ≤ (1/2 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/4 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/2 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (2019883487003/5485281280000 : ℝ)*(h-(1/4 : ℝ))^0*((1/2 : ℝ)-h)^4 + (466459767890329/137132032000000 : ℝ)*(h-(1/4 : ℝ))^1*((1/2 : ℝ)-h)^3 + (713814525561149/68566016000000 : ℝ)*(h-(1/4 : ℝ))^2*((1/2 : ℝ)-h)^2 + (80895420946951/6856601600000 : ℝ)*(h-(1/4 : ℝ))^3*((1/2 : ℝ)-h)^1 + (75780256066497/17141504000000 : ℝ)*(h-(1/4 : ℝ))^4*((1/2 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile7 (h : ℝ) (hl : (1/2 : ℝ) ≤ h) (hr : h ≤ (1 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/2 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (75780256066497/274264064000000 : ℝ)*(h-(1/2 : ℝ))^0*((1 : ℝ)-h)^4 + (504885968063209/274264064000000 : ℝ)*(h-(1/2 : ℝ))^1*((1 : ℝ)-h)^3 + (145706801317399/34283008000000 : ℝ)*(h-(1/2 : ℝ))^2*((1 : ℝ)-h)^2 + (67488325801241/17141504000000 : ℝ)*(h-(1/2 : ℝ))^3*((1 : ℝ)-h)^1 + (19556/15625 : ℝ)*(h-(1/2 : ℝ))^4*((1 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
theorem regional_example_valid (h : ℝ) (hl : 0 ≤ h) (hr : h ≤ 1) : 0 ≤ regionalExample h := by
  by_cases z0 : h ≤ (1/8 : ℝ)
  · exact tile0 h hl z0
  by_cases z1 : h ≤ (5/32 : ℝ)
  · exact tile1 h (le_of_not_ge z0) z1
  by_cases z2 : h ≤ (21/128 : ℝ)
  · exact tile2 h (le_of_not_ge z1) z2
  by_cases z3 : h ≤ (11/64 : ℝ)
  · exact tile3 h (le_of_not_ge z2) z3
  by_cases z4 : h ≤ (3/16 : ℝ)
  · exact tile4 h (le_of_not_ge z3) z4
  by_cases z5 : h ≤ (1/4 : ℝ)
  · exact tile5 h (le_of_not_ge z4) z5
  by_cases z6 : h ≤ (1/2 : ℝ)
  · exact tile6 h (le_of_not_ge z5) z6
  exact tile7 h (le_of_not_ge z6) hr
end HybridEriksson.Tight4889Square
#print axioms HybridEriksson.Tight4889Square.regional_example_valid
