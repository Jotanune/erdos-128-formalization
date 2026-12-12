import Rigidity_PatternBudget
import Rigidity_PatternSection
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]

theorem row_unused_budget (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j))
    (mass : ∀ j,μ.real (B j)=1/3) (alpha : kernelAlpha μ W=1/3)
    {m : ℕ} (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) {P : Finset J} (sz : P.card=m)
    {a b : J} (ab : a≠b) (ha : a∈P) (hb : b∈P) :
    let U:={y | Disjoint (membershipPattern B y) P}
    ∀ᵐ x ∂μ,x∈patternFibre B P →
      μ.real (U \ neighbours W x) = μ.real U-1/3 ∧ μ.real (U \ neighbours W x)≤μ.real (patternFibre B P) := by
  intro U
  have cap:=finite_hub_budget μ (fun p=>(wb p).1) B stable mass alpha cover sz ab ha hb
  change μ.real U≤1/3+μ.real (patternFibre B P) at cap
  have rows:=Measure.ae_ae_of_ae_prod (finite_pattern_cover μ B stable m cover).2.2
  filter_upwards [rows,(independence_degree_saturation μ wm wb triangle regular).1] with x row best
  intro hub
  change membershipPattern B x=P at hub
  have eq : (U ∩ neighbours W x : Set X) =ᵐ[μ] neighbours W x := by
    filter_upwards [row] with y off
    apply propext
    change y∈U∩neighbours W x ↔ y∈neighbours W x
    exact ⟨fun h=>h.2,fun e=>⟨by change Disjoint (membershipPattern B y) P;rw [←hub];exact (off e).symm,e⟩⟩
  have split:=measureReal_inter_add_diff (μ:=μ) (s:=U) best.1.1
  rw [measureReal_congr eq,best.2,alpha] at split
  constructor <;> linarith

theorem row_pair_alpha (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) {m : ℕ} (size : Fintype.card J=3*m)
    (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) {P Q R : Finset J}
    (p : P.card=m) (q : Q.card=m) (r : R.card=m)
    (pq : Disjoint P Q) (pr : Disjoint P R) (qr : Disjoint Q R) :
    let T:=patternFibre B Q∪patternFibre B R
    ∀ᵐ x ∂μ,x∈patternFibre B P → μ.real (neighbours W x∩T)=localAlpha μ W T := by
  intro T
  have iso:=isolated_pattern_pair μ B stable size cover p q r pq pr qr
  have tm : MeasurableSet T := (measurable_patternFibre (fun j=>(stable j).1) Q).union
    (measurable_patternFibre (fun j=>(stable j).1) R)
  filter_upwards [iso,(independence_degree_saturation μ wm wb triangle regular).1] with x localPair row
  exact fun hp=>maximal_section_mass μ (fun e=>(wb e).1) sy row.1 row.2 tm (localPair hp)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.row_unused_budget
#print axioms SparseHalfSuite.Graphon.row_pair_alpha
