import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
namespace HybridEriksson
noncomputable def regionalExample (h : ℝ) : ℝ := ((39532055/42668032 : ℝ) * (1241/10000 : ℝ)*(h+(1/4 : ℝ))^2*(1-h)-4*(1/4 : ℝ)*(1241/10000 : ℝ)*h*(1-h)+8*(1/4 : ℝ)*(489/20000 : ℝ)*((1/2 : ℝ)+(1/8 : ℝ)*h)*h^2*(1+h))
private theorem tile0 (h : ℝ) (hl : (0 : ℝ) ≤ h) (hr : h ≤ (1/8 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(0 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/8 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (9811856051/333344000 : ℝ)*(h-(0 : ℝ))^0*((1/8 : ℝ)-h)^4 + (1066095486553/13333760000 : ℝ)*(h-(0 : ℝ))^1*((1/8 : ℝ)-h)^3 + (509633505373/6666880000 : ℝ)*(h-(0 : ℝ))^2*((1/8 : ℝ)-h)^2 + (1604559256997/53335040000 : ℝ)*(h-(0 : ℝ))^3*((1/8 : ℝ)-h)^1 + (222302202497/53335040000 : ℝ)*(h-(0 : ℝ))^4*((1/8 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile1 (h : ℝ) (hl : (1/8 : ℝ) ≤ h) (hr : h ≤ (3/16 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/8 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (3/16 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (222302202497/3333440000 : ℝ)*(h-(1/8 : ℝ))^0*((3/16 : ℝ)-h)^4 + (1063067172967/6666880000 : ℝ)*(h-(1/8 : ℝ))^1*((3/16 : ℝ)-h)^3 + (1640353664849/13333760000 : ℝ)*(h-(1/8 : ℝ))^2*((3/16 : ℝ)-h)^2 + (883564242449/26667520000 : ℝ)*(h-(1/8 : ℝ))^3*((3/16 : ℝ)-h)^1 + (76870989859/26667520000 : ℝ)*(h-(1/8 : ℝ))^4*((3/16 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile2 (h : ℝ) (hl : (3/16 : ℝ) ≤ h) (hr : h ≤ (13/64 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(3/16 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (13/64 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (76870989859/104170000 : ℝ)*(h-(3/16 : ℝ))^0*((13/64 : ℝ)-h)^4 + (653855554731/416680000 : ℝ)*(h-(3/16 : ℝ))^1*((13/64 : ℝ)-h)^3 + (1557892171813/1666720000 : ℝ)*(h-(3/16 : ℝ))^2*((13/64 : ℝ)-h)^2 + (722981350937/6666880000 : ℝ)*(h-(3/16 : ℝ))^3*((13/64 : ℝ)-h)^1 + (33398939709/6666880000 : ℝ)*(h-(3/16 : ℝ))^4*((13/64 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile3 (h : ℝ) (hl : (13/64 : ℝ) ≤ h) (hr : h ≤ (105/512 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(13/64 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (105/512 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (133595758836/6510625 : ℝ)*(h-(13/64 : ℝ))^0*((105/512 : ℝ)-h)^4 + (479380478587/13021250 : ℝ)*(h-(13/64 : ℝ))^1*((105/512 : ℝ)-h)^3 + (2942956910527/104170000 : ℝ)*(h-(13/64 : ℝ))^2*((105/512 : ℝ)-h)^2 + (23413387408593/833360000 : ℝ)*(h-(13/64 : ℝ))^3*((105/512 : ℝ)-h)^1 + (24454237667/1515200 : ℝ)*(h-(13/64 : ℝ))^4*((105/512 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile4 (h : ℝ) (hl : (105/512 : ℝ) ≤ h) (hr : h ≤ (53/256 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(105/512 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (53/256 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (24454237667/1515200 : ℝ)*(h-(105/512 : ℝ))^0*((53/256 : ℝ)-h)^4 + (84185258326207/833360000 : ℝ)*(h-(105/512 : ℝ))^1*((53/256 : ℝ)-h)^3 + (102929634018529/416680000 : ℝ)*(h-(105/512 : ℝ))^2*((53/256 : ℝ)-h)^2 + (10646410227169/41668000 : ℝ)*(h-(105/512 : ℝ))^3*((53/256 : ℝ)-h)^1 + (9725546151199/104170000 : ℝ)*(h-(105/512 : ℝ))^4*((53/256 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile5 (h : ℝ) (hl : (53/256 : ℝ) ≤ h) (hr : h ≤ (27/128 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(53/256 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (27/128 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (9725546151199/1666720000 : ℝ)*(h-(53/256 : ℝ))^0*((27/128 : ℝ)-h)^4 + (5770409334413/151520000 : ℝ)*(h-(53/256 : ℝ))^1*((27/128 : ℝ)-h)^3 + (14902066596067/166672000 : ℝ)*(h-(53/256 : ℝ))^2*((27/128 : ℝ)-h)^2 + (36621537361661/416680000 : ℝ)*(h-(53/256 : ℝ))^3*((27/128 : ℝ)-h)^1 + (6401806275143/208340000 : ℝ)*(h-(53/256 : ℝ))^4*((27/128 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile6 (h : ℝ) (hl : (27/128 : ℝ) ≤ h) (hr : h ≤ (7/32 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(27/128 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (7/32 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (6401806275143/3333440000 : ℝ)*(h-(27/128 : ℝ))^0*((7/32 : ℝ)-h)^4 + (8040027588011/666688000 : ℝ)*(h-(27/128 : ℝ))^1*((7/32 : ℝ)-h)^3 + (22653508895777/833360000 : ℝ)*(h-(27/128 : ℝ))^2*((7/32 : ℝ)-h)^2 + (5387566509629/208340000 : ℝ)*(h-(27/128 : ℝ))^3*((7/32 : ℝ)-h)^1 + (91829314411/10417000 : ℝ)*(h-(27/128 : ℝ))^4*((7/32 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile7 (h : ℝ) (hl : (7/32 : ℝ) ≤ h) (hr : h ≤ (1/4 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(7/32 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/4 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (91829314411/2666752000 : ℝ)*(h-(7/32 : ℝ))^0*((1/4 : ℝ)-h)^4 + (3795364931471/13333760000 : ℝ)*(h-(7/32 : ℝ))^1*((1/4 : ℝ)-h)^3 + (1338999632449/1666720000 : ℝ)*(h-(7/32 : ℝ))^2*((1/4 : ℝ)-h)^2 + (4625292509/5208500 : ℝ)*(h-(7/32 : ℝ))^3*((1/4 : ℝ)-h)^1 + (2180200989/6510625 : ℝ)*(h-(7/32 : ℝ))^4*((1/4 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile8 (h : ℝ) (hl : (1/4 : ℝ) ≤ h) (hr : h ≤ (1/2 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/4 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/2 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (2180200989/26667520000 : ℝ)*(h-(1/4 : ℝ))^0*((1/2 : ℝ)-h)^4 + (16117155257/13333760000 : ℝ)*(h-(1/4 : ℝ))^1*((1/2 : ℝ)-h)^3 + (116398889069/21334016000 : ℝ)*(h-(1/4 : ℝ))^2*((1/2 : ℝ)-h)^2 + (778649600827/106670080000 : ℝ)*(h-(1/4 : ℝ))^3*((1/2 : ℝ)-h)^1 + (158761807223/53335040000 : ℝ)*(h-(1/4 : ℝ))^4*((1/2 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile9 (h : ℝ) (hl : (1/2 : ℝ) ≤ h) (hr : h ≤ (1 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/2 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (158761807223/853360640000 : ℝ)*(h-(1/2 : ℝ))^0*((1 : ℝ)-h)^4 + (1126492085849/853360640000 : ℝ)*(h-(1/2 : ℝ))^1*((1 : ℝ)-h)^3 + (248116370299/77578240000 : ℝ)*(h-(1/2 : ℝ))^2*((1 : ℝ)-h)^2 + (2590920333671/853360640000 : ℝ)*(h-(1/2 : ℝ))^3*((1 : ℝ)-h)^1 + (489/500 : ℝ)*(h-(1/2 : ℝ))^4*((1 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
theorem regional_example_valid (h : ℝ) (hl : 0 ≤ h) (hr : h ≤ 1) : 0 ≤ regionalExample h := by
  by_cases z0 : h ≤ (1/8 : ℝ)
  · exact tile0 h hl z0
  by_cases z1 : h ≤ (3/16 : ℝ)
  · exact tile1 h (le_of_not_ge z0) z1
  by_cases z2 : h ≤ (13/64 : ℝ)
  · exact tile2 h (le_of_not_ge z1) z2
  by_cases z3 : h ≤ (105/512 : ℝ)
  · exact tile3 h (le_of_not_ge z2) z3
  by_cases z4 : h ≤ (53/256 : ℝ)
  · exact tile4 h (le_of_not_ge z3) z4
  by_cases z5 : h ≤ (27/128 : ℝ)
  · exact tile5 h (le_of_not_ge z4) z5
  by_cases z6 : h ≤ (7/32 : ℝ)
  · exact tile6 h (le_of_not_ge z5) z6
  by_cases z7 : h ≤ (1/4 : ℝ)
  · exact tile7 h (le_of_not_ge z6) z7
  by_cases z8 : h ≤ (1/2 : ℝ)
  · exact tile8 h (le_of_not_ge z7) z8
  exact tile9 h (le_of_not_ge z8) hr
end HybridEriksson
#print axioms HybridEriksson.regional_example_valid
