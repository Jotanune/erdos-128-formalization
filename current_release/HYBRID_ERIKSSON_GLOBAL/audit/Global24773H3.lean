import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
namespace HybridEriksson.Global24773H3
noncomputable def regionalExample (h : ℝ) : ℝ := ((2054801055/2077308928 : ℝ) * (37727/125000 : ℝ)*(h+(1/10 : ℝ))^2*(1-h)-4*(1/10 : ℝ)*(37727/125000 : ℝ)*h*(1-h)+8*(1/10 : ℝ)*(24773/1000000 : ℝ)*((1/2 : ℝ)+(1/2 : ℝ)*h)*h^2*(1+h))
private theorem tile0 (h : ℝ) (hl : (0 : ℝ) ≤ h) (hr : h ≤ (1/16 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(0 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/16 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (15504295880397/79243046875 : ℝ)*(h-(0 : ℝ))^0*((1/16 : ℝ)-h)^4 + (659891486659703/1267888750000 : ℝ)*(h-(0 : ℝ))^1*((1/16 : ℝ)-h)^3 + (305592587602947/633944375000 : ℝ)*(h-(0 : ℝ))^2*((1/16 : ℝ)-h)^2 + (2935251220764863/16228976000000 : ℝ)*(h-(0 : ℝ))^3*((1/16 : ℝ)-h)^1 + (1917865136186459/81144880000000 : ℝ)*(h-(0 : ℝ))^4*((1/16 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile1 (h : ℝ) (hl : (1/16 : ℝ) ≤ h) (hr : h ≤ (3/32 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/16 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (3/32 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (1917865136186459/5071555000000 : ℝ)*(h-(1/16 : ℝ))^0*((3/32 : ℝ)-h)^4 + (8338125530413193/10143110000000 : ℝ)*(h-(1/16 : ℝ))^1*((3/32 : ℝ)-h)^3 + (10594263632827167/20286220000000 : ℝ)*(h-(1/16 : ℝ))^2*((3/32 : ℝ)-h)^2 + (3332572037723371/40572440000000 : ℝ)*(h-(1/16 : ℝ))^3*((3/32 : ℝ)-h)^1 + (30805568930517/8114488000000 : ℝ)*(h-(1/16 : ℝ))^4*((3/32 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile2 (h : ℝ) (hl : (3/32 : ℝ) ≤ h) (hr : h ≤ (49/512 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(3/32 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (49/512 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (3943112823106176/15848609375 : ℝ)*(h-(3/32 : ℝ))^0*((49/512 : ℝ)-h)^4 + (57130571189219272/79243046875 : ℝ)*(h-(3/32 : ℝ))^1*((49/512 : ℝ)-h)^3 + (118311635969344803/158486093750 : ℝ)*(h-(3/32 : ℝ))^2*((49/512 : ℝ)-h)^2 + (824672671317032347/2535777500000 : ℝ)*(h-(3/32 : ℝ))^3*((49/512 : ℝ)-h)^1 + (64483373646535223/1267888750000 : ℝ)*(h-(3/32 : ℝ))^4*((49/512 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile3 (h : ℝ) (hl : (49/512 : ℝ) ≤ h) (hr : h ≤ (99/1024 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(49/512 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (99/1024 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (64483373646535223/79243046875 : ℝ)*(h-(49/512 : ℝ))^0*((99/1024 : ℝ)-h)^4 + (144585659239962601/63394437500 : ℝ)*(h-(49/512 : ℝ))^1*((99/1024 : ℝ)-h)^3 + (1435136487482029809/633944375000 : ℝ)*(h-(49/512 : ℝ))^2*((99/1024 : ℝ)-h)^2 + (1191985357093819183/1267888750000 : ℝ)*(h-(49/512 : ℝ))^3*((99/1024 : ℝ)-h)^1 + (363383202296422437/2535777500000 : ℝ)*(h-(49/512 : ℝ))^4*((99/1024 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile4 (h : ℝ) (hl : (99/1024 : ℝ) ≤ h) (hr : h ≤ (25/256 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(99/1024 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (25/256 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (363383202296422437/2535777500000 : ℝ)*(h-(99/1024 : ℝ))^0*((25/256 : ℝ)-h)^4 + (52309490418374113/253577750000 : ℝ)*(h-(99/1024 : ℝ))^1*((25/256 : ℝ)-h)^3 + (19739814989553441/316972187500 : ℝ)*(h-(99/1024 : ℝ))^2*((25/256 : ℝ)-h)^2 + (6230354167119703/79243046875 : ℝ)*(h-(99/1024 : ℝ))^3*((25/256 : ℝ)-h)^1 + (6286391888945252/79243046875 : ℝ)*(h-(99/1024 : ℝ))^4*((25/256 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile5 (h : ℝ) (hl : (25/256 : ℝ) ≤ h) (hr : h ≤ (13/128 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(25/256 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (13/128 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (1571597972236313/5071555000000 : ℝ)*(h-(25/256 : ℝ))^0*((13/128 : ℝ)-h)^4 + (25201605277606557/5071555000000 : ℝ)*(h-(25/256 : ℝ))^1*((13/128 : ℝ)-h)^3 + (81012099159102423/2535777500000 : ℝ)*(h-(25/256 : ℝ))^2*((13/128 : ℝ)-h)^2 + (12718656069392131/253577750000 : ℝ)*(h-(25/256 : ℝ))^3*((13/128 : ℝ)-h)^1 + (14497372578757603/633944375000 : ℝ)*(h-(25/256 : ℝ))^4*((13/128 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile6 (h : ℝ) (hl : (13/128 : ℝ) ≤ h) (hr : h ≤ (7/64 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(13/128 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (7/64 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (14497372578757603/10143110000000 : ℝ)*(h-(13/128 : ℝ))^0*((7/64 : ℝ)-h)^4 + (110375190598130581/10143110000000 : ℝ)*(h-(13/128 : ℝ))^1*((7/64 : ℝ)-h)^3 + (29153069528936709/1014311000000 : ℝ)*(h-(13/128 : ℝ))^2*((7/64 : ℝ)-h)^2 + (15478432940744571/507155500000 : ℝ)*(h-(13/128 : ℝ))^3*((7/64 : ℝ)-h)^1 + (2847897051375073/253577750000 : ℝ)*(h-(13/128 : ℝ))^4*((7/64 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile7 (h : ℝ) (hl : (7/64 : ℝ) ≤ h) (hr : h ≤ (1/8 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(7/64 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/8 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (2847897051375073/4057244000000 : ℝ)*(h-(7/64 : ℝ))^0*((1/8 : ℝ)-h)^4 + (3739266335151261/811448800000 : ℝ)*(h-(7/64 : ℝ))^1*((1/8 : ℝ)-h)^3 + (5454201729561189/507155500000 : ℝ)*(h-(7/64 : ℝ))^2*((1/8 : ℝ)-h)^2 + (3320200875187391/316972187500 : ℝ)*(h-(7/64 : ℝ))^3*((1/8 : ℝ)-h)^1 + (287371722545558/79243046875 : ℝ)*(h-(7/64 : ℝ))^4*((1/8 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile8 (h : ℝ) (hl : (1/8 : ℝ) ≤ h) (hr : h ≤ (1/4 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/8 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/4 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (143685861272779/162289760000000 : ℝ)*(h-(1/8 : ℝ))^0*((1/4 : ℝ)-h)^4 + (1852490130632653/162289760000000 : ℝ)*(h-(1/8 : ℝ))^1*((1/4 : ℝ)-h)^3 + (3728456798158491/81144880000000 : ℝ)*(h-(1/8 : ℝ))^2*((1/4 : ℝ)-h)^2 + (2393914020653259/40572440000000 : ℝ)*(h-(1/8 : ℝ))^3*((1/4 : ℝ)-h)^1 + (95728872933643/4057244000000 : ℝ)*(h-(1/8 : ℝ))^4*((1/4 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile9 (h : ℝ) (hl : (1/4 : ℝ) ≤ h) (hr : h ≤ (1/2 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/4 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1/2 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (95728872933643/64915904000000 : ℝ)*(h-(1/4 : ℝ))^0*((1/2 : ℝ)-h)^4 + (3349818355365321/324579520000000 : ℝ)*(h-(1/4 : ℝ))^1*((1/2 : ℝ)-h)^3 + (803002630436277/32457952000000 : ℝ)*(h-(1/4 : ℝ))^2*((1/2 : ℝ)-h)^2 + (47351021780297/2028622000000 : ℝ)*(h-(1/4 : ℝ))^3*((1/2 : ℝ)-h)^1 + (15128296841009/2028622000000 : ℝ)*(h-(1/4 : ℝ))^4*((1/2 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
private theorem tile10 (h : ℝ) (hl : (1/2 : ℝ) ≤ h) (hr : h ≤ (1 : ℝ)) : 0 ≤ regionalExample h := by
  have hL : 0 ≤ h-(1/2 : ℝ) := sub_nonneg.mpr hl
  have hR : 0 ≤ (1 : ℝ)-h := sub_nonneg.mpr hr
  have he : regionalExample h = (15128296841009/32457952000000 : ℝ)*(h-(1/2 : ℝ))^0*((1 : ℝ)-h)^4 + (43418759265757/16228976000000 : ℝ)*(h-(1/2 : ℝ))^1*((1 : ℝ)-h)^3 + (661441179912837/129831808000000 : ℝ)*(h-(1/2 : ℝ))^2*((1 : ℝ)-h)^2 + (2278278211581669/649159040000000 : ℝ)*(h-(1/2 : ℝ))^3*((1 : ℝ)-h)^1 + (49546/78125 : ℝ)*(h-(1/2 : ℝ))^4*((1 : ℝ)-h)^0 := by
    unfold regionalExample
    ring
  rw [he]
  positivity
theorem regional_example_valid (h : ℝ) (hl : 0 ≤ h) (hr : h ≤ 1) : 0 ≤ regionalExample h := by
  by_cases z0 : h ≤ (1/16 : ℝ)
  · exact tile0 h hl z0
  by_cases z1 : h ≤ (3/32 : ℝ)
  · exact tile1 h (le_of_not_ge z0) z1
  by_cases z2 : h ≤ (49/512 : ℝ)
  · exact tile2 h (le_of_not_ge z1) z2
  by_cases z3 : h ≤ (99/1024 : ℝ)
  · exact tile3 h (le_of_not_ge z2) z3
  by_cases z4 : h ≤ (25/256 : ℝ)
  · exact tile4 h (le_of_not_ge z3) z4
  by_cases z5 : h ≤ (13/128 : ℝ)
  · exact tile5 h (le_of_not_ge z4) z5
  by_cases z6 : h ≤ (7/64 : ℝ)
  · exact tile6 h (le_of_not_ge z5) z6
  by_cases z7 : h ≤ (1/8 : ℝ)
  · exact tile7 h (le_of_not_ge z6) z7
  by_cases z8 : h ≤ (1/4 : ℝ)
  · exact tile8 h (le_of_not_ge z7) z8
  by_cases z9 : h ≤ (1/2 : ℝ)
  · exact tile9 h (le_of_not_ge z8) z9
  exact tile10 h (le_of_not_ge z9) hr
end HybridEriksson.Global24773H3
#print axioms HybridEriksson.Global24773H3.regional_example_valid
