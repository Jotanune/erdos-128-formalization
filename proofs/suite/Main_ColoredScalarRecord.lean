import Main_ColoredParameterRows
namespace SparseHalfSuite.ColoredCuts
open Cuts Cuts.NeighbourExpressions Forest

structure CutPrices where
  region : OuterRecord
  il : ℚ
  ih : ℚ
  jl : ℚ
  jh : ℚ
  cl : ℚ
  ch : ℚ
  pl : ℚ
  ph : ℚ

def CutPrices.check (r : CutPrices):Bool:=
  let b:=r.region
  decide (3/8≤b.xl ∧ b.xh≤4339/10000 ∧ 0≤b.zl ∧ b.zh≤1 ∧ 0≤b.ll ∧ 0≤chargedFloor b ∧
    r.il=internalFloor b ∧ r.ih=internalRoof b ∧ r.jl=chargedFloor b ∧ r.jh=jHi b coloredThreshold ∧
    r.cl=b.xl*(1-b.xl)*b.ll ∧ r.ch=b.xh*(1-b.xh)*b.lh ∧ r.pl=edgeFloor b ∧ r.ph=edgeRoof b)

/-- All fifteen signed field inequalities hold simultaneously at the same
cut. The last three are its affine guard and the two interpolated ends. -/
theorem CutPrices.physical (r : CutPrices) (ok : r.check=true) {x z i L : ℝ}
    (fit : InBox (coord4 x z i L) r.region.box)
    (floor : 4*(coloredThreshold:ℝ)*(1-x)^2≤shoreJ coloredThreshold x z)
    (pure : PureOuter coloredThreshold x z) (low : 1/25≤ i) (shore : shoreJ coloredThreshold x z≤ i)
    (purchase : (coloredThreshold:ℝ)≤ i-shoreJ coloredThreshold x z+cutEnvelope x)
    (flip : 2*shoreJ coloredThreshold x z/(1-x)^2≤x/(1-x)*L)
    (pl : 151/1000≤ i+x*(1-x)*L) (ph : i+x*(1-x)*L≤3197/20000)
    (affine : 2/47≤ i+3/20*(i+x*(1-x)*L-151/1000)):
    let b:=r.region
    let j:=shoreJ coloredThreshold x z
    let xy:=x*(1-x)
    let C:=xy*L
    let P:=i+C
    (b.xl:ℝ)≤x ∧ x≤b.xh ∧ (r.il:ℝ)≤ i ∧ i≤r.ih ∧ (r.jl:ℝ)≤j ∧ j≤r.jh ∧
    (r.cl:ℝ)≤C ∧ C≤r.ch ∧ (r.pl:ℝ)≤P ∧ P≤r.ph ∧ (b.ll:ℝ)*xy≤C ∧ C≤(b.lh:ℝ)*xy ∧
    0≤ i+(3/20)*P-61291/940000 ∧ interpolateShore x b.zl≤j ∧ j≤ interpolateShore x b.zh:=by
  intro b j xy C P
  simp only [CutPrices.check,decide_eq_true_eq] at ok
  obtain ⟨xl,xh,zl,zh,ll,j0,il,ih,jl,jh,cl,ch,plEq,phEq⟩:=ok
  have xl' : ((3/8:ℚ):ℝ)≤(b.xl:ℝ):=Rat.cast_le.mpr xl
  have xh' : (b.xh:ℝ)≤((4339/10000:ℚ):ℝ):=Rat.cast_le.mpr xh
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at xl' xh'
  have first : (b.xl:ℝ)≤x:=(fit 0).1
  have last : x≤(b.xh:ℝ):=(fit 0).2
  have start : (1/3:ℝ)≤b.xl:=by linarith only [xl']
  have finish : (b.xh:ℝ)<1/2:=by linarith only [xh']
  have ⟨jm,jM⟩:=colored_shore_bounds b fit start finish (by exact_mod_cast zl) (by exact_mod_cast zh) floor pure
  have ⟨im,iM,_,cm,cM,pm,pM⟩:=colored_cost_bounds b fit start finish (by exact_mod_cast ll)
    (by exact_mod_cast j0) jm low shore purchase flip pl ph
  have xp : 0≤xy:=by dsimp only [xy];exact mul_nonneg (by linarith only [first,xl']) (by linarith only [last,xh'])
  have l : (b.ll:ℝ)≤L:=(fit 3).1
  have u : L≤(b.lh:ℝ):=(fit 3).2
  obtain ⟨zm,zM⟩:=colored_parameter_rows b fit (xl'.trans first) (last.trans xh')
  refine ⟨first,last,il ▸ im,ih ▸ iM,jl ▸ jm,jh ▸ jM,cl ▸ cm,ch ▸ cM,plEq ▸ pm,phEq ▸ pM,?_,?_,?_,zm,zM⟩
  · dsimp only [C];linarith only [mul_le_mul_of_nonneg_left l xp]
  · dsimp only [C];linarith only [mul_le_mul_of_nonneg_left u xp]
  · dsimp only [P,C,xy];linarith only [affine]

end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.CutPrices.physical
