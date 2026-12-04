import Main_ColoredAuxiliaryGlobal
import Main_ColoredSecondaryWindow
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts Minimum PentagonGluing DegreeReduction CubicLaw PathStructure
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]

/-- Every field in the four-site table has nonnegative mean for one common
choice of auxiliary shore. Global cut optimality and the restricted cut
of the outer shore are used exactly where their respective rows require. -/
theorem projection_cut_law (E:I→I→Prop) [DecidableRel E] (tf:R4Sphere.TF (matrixOf E))
    (w:V I) (hw:capacities w) (S:Finset I) (minimum:∀ R,insideCost (matrixOf E) w S≤ insideCost (matrixOf E) w R)
    (n:Fin 17) {x z i L:ℝ} (dom:PriceDomain (archiveCutPrice n).region x z i L)
    (mx:value w S=x) (my:value w Sᶜ=1-x) (xp:0<x) (band:x≤4339/10000)
    (internal:energy (matrixOf E) (shore w Sᶜ)=shoreJ coloredThreshold x z)
    (bad:489/20000≤beta (matrixOf E) w) (bi:DiscreteParts 2 (1/16)) (tri:DiscreteParts 3 (1/36))
    (bcl:DensityCut (Set.Iio (2486/10000)) (1/25)):
    ∃ U V:Finset I,U∪V=Sᶜ ∧ Disjoint U V ∧ value w U≤value w V ∧
    ∀ f:SubcutField,0≤average (sample w 4) (fun u=>((f.num (auxObservation E S U u):Int):ℝ)/23500000):=by
  let A:=matrixOf E
  have yp:0<value w Sᶜ:=by rw [my];linarith only [band]
  have low:2*energy A (shore w Sᶜ)/(value w Sᶜ)^2<2486/10000:=by rw [my,internal];exact physical_low_shore n dom
  obtain ⟨U,V,un,dis,small,cc,flip⟩:=secondary_local_rows A tf hw Sᶜ yp low bcl
  have lowcost:=cc 1 (by norm_num)
  have cutLow:energy A (shore w U)+energy A (shore w V)≤(1/25)*(value w Sᶜ)^2:=by linarith only [lowcost]
  have cutHigh:energy A (shore w U)+energy A (shore w V)≤(2/47)*(value w Sᶜ)^2:=by nlinarith only [cutLow,sq_nonneg (value w Sᶜ)]
  have sum_mass (R:Finset I):(∑ j,shore w R j)=value w R:=by simp [shore,value]
  have total:=congrArg (fun v:I→ℝ=>∑ j,v j) (secondary_partition w S U V un dis)
  change (∑ j,(shore w S j+shore w U j+shore w V j))=∑ j,w j at total
  simp only [sum_add_distrib,sum_mass,hw.2] at total
  have half:value w U≤1/2:=by linarith only [total,small,mx,xp]
  refine ⟨U,V,un,dis,small,?_⟩
  have coreU:U⊆Sᶜ:=(shade_partition S U V un dis).1
  intro f
  cases f with
  | smaller=>
    simp_rw [smaller_on_shore E S U V un dis]
    exact (auxiliary_cut_changes A w hw S U V minimum small).1
  | cut low p q e=>
    simp_rw [cut_on_shore E S U V un dis]
    exact lifted_cut_payoff A w hw S U V _ _ e _ (by cases low <;> first | exact cutHigh | exact cutLow)
  | global side=>
    simp_rw [global_on_shore E S U V un dis]
    exact (auxiliary_cut_changes A w hw S U V minimum small).2 _
  | cubic side=>
    simp_rw [cubic_on_shore E S U coreU]
    exact secondary_cubic_rows A tf w hw U half bad bi tri side
  | flip side t e=>
    simp_rw [flip_on_shore E S U V un dis]
    apply sampled_flip A w hw _ _ _ e
    intro K pos
    cases side
    · exact (flip K pos).1
    · exact (flip K pos).2
  | quota r side tail=>
    exact projected_quotas E tf w hw S U V un dis small (mx.symm▸xp) (mx.symm▸band) bad bi tri r side tail
end
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projection_cut_law
