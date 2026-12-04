import Main_ColoredFrozenFrontier
import Main_ColoredMeanDegrees
import Main_RegionalGuards
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts Minimum MaskCode PentagonGluing DegreeReduction CubicLaw PathStructure Forest
variable {I:Type} [Fintype I] [DecidableEq I]

/-- A graph, an actual extremal weighted minimum cut in the retained regional wedge, and its coordinates. -/
structure RegionalPoint (E:I→I→Prop) [DecidableRel E] (S:Finset I) (w:V I) (x z L:ℝ):Prop where
  symmetry:Symmetric E
  loopless:Irreflexive E
  triangleFree:PathStructure.TriangleFree E
  probability:capacities w
  positive:∀ v,0<w v
  extremal:∀ p,capacities p→beta (matrixOf E) p≤beta (matrixOf E) w
  minimum:TraceCut.orientedMinimum E w S
  wedge:TraceCut.strictWedge E w
  bad:489/20000≤beta (matrixOf E) w
  bisection:DiscreteParts 2 (1/16)
  trisection:DiscreteParts 3 (1/36)
  bcl:DensityCut (Set.Iio (2486/10000)) (1/25)
  mass:value w S=x
  right:energy (matrixOf E) (shore w Sᶜ)=shoreJ coloredThreshold x z
  cross:form (matrixOf E) (shore w S) (shore w Sᶜ)=x*(1-x)*L

theorem RegionalPoint.prices {E:I→I→Prop} [DecidableRel E] {S:Finset I} {w:V I} {x z L:ℝ}
    (h:RegionalPoint E S w x z L):FrontierPoint E S w x z L:=by
  let A:=matrixOf E
  let X:=shore w S
  let Y:=shore w Sᶜ
  let t:ℝ:=489/20000
  have tr:=Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree
  have mx:(∑ k,X k)=x:=by simpa [X,shore,value] using h.mass
  obtain ⟨il,_ih,pl,ph,aff,xl,xh⟩:=h.wedge S h.minimum
  rw [h.mass] at xl xh
  have small:x≤1/2:=by linarith only [xh]
  have low:1/3≤x:=by linarith only [xl]
  have big:1/2<1-x:=by linarith only [xh]
  have my:(∑ k,Y k)=1-x:=by
    have parts:=congrArg (fun v:I→ℝ=>∑ j,v j) (shore_decomposition w S)
    change (∑ k,(X k+Y k))=∑ k,w k at parts
    rw [sum_add_distrib,mx,h.probability.2] at parts;linarith
  have bad:t≤beta A w:=h.bad
  have cap (v:I):row A w v≤919/2500:=by
    by_contra! above
    have cheap:=Completion.high_degree h.symmetry h.loopless h.triangleFree h.probability
      Completion.discrete_completion_proved above.le
    change beta A w≤152779/6250000 at cheap
    have impossible:(152779/6250000:ℝ)<t:=by norm_num [t]
    exact (bad.trans cheap).not_gt impossible
  have pos:0≤(coloredThreshold:ℝ):=by norm_num [coloredThreshold]
  have threshold:(coloredThreshold:ℝ)=t:=by norm_num [coloredThreshold,t]
  have floor:=proportional_shore A tr.symmetry h.probability Sᶜ my big.le bad
  have pure:=pure_outer_necessary A tr h.probability S pos big mx h.right (threshold.symm▸bad)
  have pay:=shore_envelope h.symmetry h.loopless h.triangleFree h.probability
    Completion.discrete_completion_proved S h.mass low small
  have non:0≤energy A X:=div_nonneg (Deletion.nonnegative_form A
    (fun k l=>by rcases tr.entries k l with q|q <;> simp [A,q]) _ _ (shore_nonneg h.probability _) (shore_nonneg h.probability _)) (by norm_num)
  have sum:energy A X+energy A Y=insideCost A w S:=rfl
  have decomp:=R4Rounding.splitCost A tr.symmetry X Y 1 1
  simp only [one_mul,one_pow,mul_one,X,Y,shore_decomposition] at decomp
  have P:energy A w=insideCost A w S+x*(1-x)*L:=by rw [←h.cross,←sum];exact decomp
  have right:energy A Y=shoreJ coloredThreshold x z:=h.right
  have YX:form A Y X=x*(1-x)*L:=by rw [form_symm tr.symmetry Y X];exact h.cross
  have flip:2*energy A Y≤form A Y X:=(cut_degree_prices A tr.symmetry
    (fun k=>by simp [A,matrixOf,h.loopless k]) w h.probability S h.minimum.2 (fun k _=>cap k)).1
  rw [YX,right] at flip
  have divided:2*shoreJ coloredThreshold x z/(1-x)^2≤x/(1-x)*L:=by
    have yp:0<1-x:=by linarith only [big]
    have eq: x/(1-x)*L=(x*(1-x)*L)/(1-x)^2:=by field_simp;ring
    rw [eq];exact div_le_div_of_nonneg_right flip (sq_nonneg _)
  rw [P] at pl ph aff
  refine ⟨h.symmetry,h.loopless,h.triangleFree,h.probability,h.positive,h.extremal,h.minimum.2,h.bad,
    cap,h.bisection,h.trisection,h.bcl,h.mass,h.right,h.cross,xh.le,il.le,?_,pure,?_,?_,divided,pl.le,ph,aff.le⟩
  · rw [←right,threshold];exact floor
  · linarith only [sum,non,right]
  · change beta A w≤energy A X+cutEnvelope x at pay
    rw [←right,threshold];linarith only [bad,pay,sum]
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.RegionalPoint.prices
