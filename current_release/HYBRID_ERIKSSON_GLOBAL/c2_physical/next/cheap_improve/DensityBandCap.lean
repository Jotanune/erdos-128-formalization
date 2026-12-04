import CutCoverageVariance
import Main_ForestSiteDomain
open Finset R3Spectral CheapCutTwoRoots
namespace CheapDiscount
open SparseHalfSuite SparseHalfSuite.Cuts SparseHalfSuite.Minimum SparseHalfSuite.PathStructure SparseHalfSuite.DegreeReduction SparseHalfSuite.Deletion
variable {I : Type} [Fintype I]

theorem coverage_variance_cap (q:Law I) (d W:I→ℝ) {a b r:ℝ}
    (flo:∀ v,0<q.w v → a*d v≤W v) (cei:∀ v,0<q.w v → W v+a*d v≤b) (mean:q.E d=r) :
    let L:=q.E W
    let V:=q.E (fun v=>(d v-r)^2)
    q.E (fun v=>(W v-L)^2)≤b*L-L^2-b*a*r+a^2*(r^2+V) := by
  intro L V
  have pos:q.E (fun v=>(W v-a*d v)*(b-W v-a*d v))≥0:=by
    apply sum_nonneg;intro v _
    rcases eq_or_lt_of_le (q.nn v) with eq|lt
    · simp [←eq]
    · exact mul_nonneg lt.le (mul_nonneg (sub_nonneg.mpr (flo v lt)) (by linarith only [cei v lt]))
  have form v:(W v-a*d v)*(b-W v-a*d v)=b*W v-(W v)^2-(b*a)*d v+a^2*(d v)^2:=by ring
  have cW v:(W v-L)^2=(W v)^2-(2*L)*W v+L^2:=by ring
  have cd v:(d v-r)^2=(d v)^2-(2*r)*d v+r^2:=by ring
  simp only [form,Law.add,Law.sub,Law.scale,mean] at pos
  simp only [V,cW,cd,Law.add,Law.sub,Law.scale,Law.const,mean]
  dsimp only [L];nlinarith only [pos]

variable [DecidableEq I]
theorem threshold_degree_cap (E:I→I→Prop) [DecidableRel E] (sy:Symmetric E) (ir:Irreflexive E)
    (tf:TriangleFree E) {w:V I} (hw:capacities w) {T:ℝ} (low:19/800≤T)
    (bad:T≤beta (matrixOf E) w) (v:I) : row (matrixOf E) w v<373/1000 := by
  apply forest_degree_cap sy ir tf hw (by linarith only [low] : 0<T) (by norm_num) _ bad
  have cap:cutEnvelope (373/1000)<(19:ℝ)/800:=by norm_num [cutEnvelope,SparseHalfSuite.Completion.lowerEnvelope]
  exact cap.trans_le low

theorem shore_degree_sum (A:M I) (w:V I) (Z:Finset I) (p q:Law I) {x y:ℝ}
    (sy:∀ v z,A v z=A z v)
    (xw:∀ v,shore w Z v=x*p.w v) (yw:∀ v,shore w Zᶜ v=y*q.w v) (v:I) :
    row A w v=x*coverage p A v+y*degrees q A v := by
  have sx:row A (shore w Z) v=x*coverage p A v:=by
    change (∑ z,A v z*shore w Z z)=x*(∑ z,p.w z*A z v)
    rw [mul_sum];apply sum_congr rfl;intro z _;rw [xw,sy v z];ring
  have yy:row A (shore w Zᶜ) v=y*degrees q A v:=by
    change (∑ z,A v z*shore w Zᶜ z)=y*(∑ z,q.w z*A v z)
    rw [mul_sum];apply sum_congr rfl;intro z _;rw [yw];ring
  rw [←sx,←yy];simp only [row,←sum_add_distrib];apply sum_congr rfl;intro z _
  by_cases h:z∈Z <;> simp [shore,h]

theorem physical_coverage_variance_cap (A:M I) (w:V I) (Z:Finset I) (p q:Law I) {x y δ r:ℝ}
    (sy:∀ v z,A v z=A z v) (diag:∀ v,A v v=0) (xp:0<x) (yp:0<y)
    (xw:∀ v,shore w Z v=x*p.w v) (yw:∀ v,shore w Zᶜ v=y*q.w v)
    (mini:∀ Z',insideCost A w Z ≤ insideCost A w Z')
    (cap:∀ v,row A w v≤δ) (de:E2 q A=r) :
    let d:=degrees q A
    let W:=coverage p A
    let L:=q.E W
    let V:=q.E (fun v=>(d v-r)^2)
    q.E (fun v=>(W v-L)^2)≤(δ/x)*L-L^2-(δ/x)*(y/x)*r+(y/x)^2*(r^2+V) := by
  apply coverage_variance_cap q (degrees q A) (coverage p A) (cut_degree_support A w Z p q sy diag xp yp xw yw mini) _ de
  intro v _
  apply (le_div_iff₀ xp).mpr
  have e:=shore_degree_sum A w Z p q sy xw yw v
  have eq:(coverage p A v+y/x*degrees q A v)*x=x*coverage p A v+y*degrees q A v:=by field_simp;ring
  rw [eq,←e];exact cap _
end CheapDiscount
#print axioms CheapDiscount.physical_coverage_variance_cap
#print axioms CheapDiscount.threshold_degree_cap
