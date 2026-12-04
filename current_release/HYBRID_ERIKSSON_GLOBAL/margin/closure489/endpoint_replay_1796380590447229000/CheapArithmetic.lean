import CheapMomentStability
namespace CheapCutTwoRoots
noncomputable abbrev T : ℝ := 23999999/1000000000
noncomputable abbrev xl : ℝ := 399945/1000000
noncomputable abbrev xh : ℝ := 400055/1000000
noncomputable abbrev rl : ℝ := 19199/100000
noncomputable abbrev rh : ℝ := 2001/10000
noncomputable abbrev epsCap : ℝ := 85/1000000
noncomputable abbrev pCap : ℝ := 48/1000000
noncomputable abbrev lCap : ℝ := (T/xh-1/25)/(xl*(1/2-xl))*(1-((1/2-xl)/(1-xh))*pCap/rl)-epsCap/rl
noncomputable abbrev deficit : ℝ := rh*(1-2*lCap)+2*epsCap
noncomputable abbrev hCap : ℝ := (deficit+2*epsCap)/rl
noncomputable abbrev normFloor : ℝ := 2*rl-4*deficit-(8*deficit+epsCap)/rl
noncomputable abbrev newCut : ℝ := xh^2*hCap/2+(1-xl)^2*deficit/2+xh*(1-xl)*(1+2*hCap-normFloor)/4
noncomputable abbrev minCut : ℝ := T/xh-xl*(1/2-xl)/2

theorem enclosure :
    (1/1000000000:ℝ) ≤ (2/5-xl)^2*(27/80) ∧
    (1/1000000000:ℝ) ≤ (xh-2/5)^2*(27/80) ∧
    (1/1000000000:ℝ) ≤ (28/1000000000)*(1-xh)^2*(1/2-xh) ∧
    rh*(28/1000000000) ≤ pCap*(119/1000000) ∧
    0≤epsCap-rh*pCap ∧ rh*(28/1000000000) ≤ (epsCap-rh*pCap)^2 := by
  norm_num [xl,xh,rh,pCap,epsCap]

theorem cut_contradiction {i:ℝ} (original : minCut ≤ i) (alternative : i ≤ newCut) : False := by
  have prices : newCut < minCut := by
    norm_num [newCut,minCut,hCap,deficit,lCap,normFloor,T,xl,xh,rl,rh,pCap,epsCap]
  linarith only [original,alternative,prices]

end CheapCutTwoRoots
#print axioms CheapCutTwoRoots.enclosure
#print axioms CheapCutTwoRoots.cut_contradiction


