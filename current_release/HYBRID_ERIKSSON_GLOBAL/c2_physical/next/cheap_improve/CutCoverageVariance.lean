import VarianceAndTail
import Main_MinCut
open Finset CheapCutTwoRoots R3Spectral
namespace CheapDiscount
open SparseHalfSuite SparseHalfSuite.Cuts
variable {I : Type} [Fintype I]

/-- At every supported site the smaller shore degree is internal. Integrating its product
with the nonnegative uncovered cross degree bounds the variance of the coverage. -/
theorem coverage_variance (q:Law I) (d W:I→ℝ) (α r D:ℝ)
    (floor:∀ v,0<q.w v → α*d v≤W v) (one:∀ v,W v≤1) (mean:q.E d=r)
    (missing:D=r-2*q.E (fun v=>d v*W v)) :
    let L:=q.E W
    let V:=q.E (fun v=>(d v-r)^2)
    let wVar:=q.E (fun v=>(W v-L)^2)
    wVar≤L*(1-L)-α*(r+D)/2 ∧
      (r*(1-2*L)-D)^2≤4*V*wVar ∧ q.E (fun v=>(2*W v-1)^2)≤1-2*α*(r+D) := by
  intro L V wVar
  have pos:q.E (fun v=>(W v-α*d v)*(1-W v))≥0 := by
    apply sum_nonneg;intro v _
    rcases eq_or_lt_of_le (q.nn v) with eq|lt
    · simp [←eq]
    · exact mul_nonneg lt.le (mul_nonneg (sub_nonneg.mpr (floor v lt)) (sub_nonneg.mpr (one v)))
  have exp (v:I):(W v-α*d v)*(1-W v)=W v-(W v)^2-α*d v+α*(d v*W v):=by ring
  simp only [exp,Law.add,Law.sub,Law.scale,mean] at pos
  have cent (v:I):(W v-L)^2=W v^2-2*L*W v+L^2:=by ring
  have wV:wVar=q.E (fun v=>W v^2)-L^2:=by dsimp only [wVar];simp only [cent,Law.add,Law.sub,Law.scale,Law.const];dsimp only [L];ring
  have av (v:I):(d v-r)*(W v-L)=d v*W v-r*W v-d v*L+r*L:=by ring
  have cov:=finite_cs q (fun v=>d v-r) (fun v=>W v-L)
  simp only [av,Law.add,Law.sub,Law.scale,Law.scaleR,Law.const,mean,sub_add_cancel] at cov
  have mb:r*(1-2*L)-D=2*(q.E (fun v=>d v*W v)-r*q.E W):=by rw [missing];dsimp only [L];ring
  have t2 (v:I):(2*W v-1)^2=4*W v^2-4*W v+1:=by ring
  refine ⟨?_,?_,?_⟩
  · rw [wV,missing];dsimp only [L];nlinarith only [pos]
  · rw [mb];dsimp only [V,wVar];nlinarith only [cov]
  · simp only [t2,Law.add,Law.sub,Law.scale,Law.const];rw [missing];nlinarith only [pos]

variable [DecidableEq I]
theorem cut_degree_support (A:M I) (w:V I) (Z:Finset I) (p q:Law I) {x y:ℝ}
    (sy:∀ v z,A v z=A z v) (diag:∀ v,A v v=0) (xp:0<x) (yp:0<y)
    (xw:∀ v,shore w Z v=x*p.w v) (yw:∀ v,shore w Zᶜ v=y*q.w v)
    (mi:∀ Z',insideCost A w Z ≤ insideCost A w Z') (v:I) (pos:0<q.w v) :
    (y/x)*degrees q A v≤coverage p A v := by
  have ny:0<shore w Zᶜ v:=(yw v) ▸ mul_pos yp pos
  have hz:v∉Z:=by intro h;simp [shore,h] at ny
  have w0:0<w v:=by simpa [shore,hz] using ny
  have flip:=mincut_crossing sy (diag v) hz w0 mi
  have lx:row A (shore w Z) v=x*coverage p A v:=by
    change (∑ z,A v z*shore w Z z)=x*(∑ z,p.w z*A z v)
    rw [mul_sum];apply sum_congr rfl;intro z _;rw [xw,sy v z];ring
  have ly:row A (shore w Zᶜ) v=y*degrees q A v:=by
    change (∑ z,A v z*shore w Zᶜ z)=y*(∑ z,q.w z*A v z)
    rw [mul_sum];apply sum_congr rfl;intro z _;rw [yw];ring
  have sp:row A w v=row A (shore w Z) v+row A (shore w Zᶜ) v:=by
    simp only [row,←sum_add_distrib];apply sum_congr rfl;intro z _
    by_cases h:z∈Z <;> simp [shore,h]
  rw [sp,lx,ly] at flip
  have eq:(y/x)*degrees q A v=(y*degrees q A v)/x:=by ring
  rw [eq];apply (div_le_iff₀ xp).mpr
  rw [mul_comm (coverage p A v)]
  linarith only [flip]
end CheapDiscount
#print axioms CheapDiscount.coverage_variance
#print axioms CheapDiscount.cut_degree_support

