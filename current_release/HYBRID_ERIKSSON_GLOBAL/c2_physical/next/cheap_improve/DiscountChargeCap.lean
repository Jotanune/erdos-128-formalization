import DensityBandCap
import BiasedGraph
open Finset R3Spectral CheapCutTwoRoots
namespace CheapDiscount
open SparseHalfSuite SparseHalfSuite.Cuts
variable {I : Type} [Fintype I] [DecidableEq I]

theorem supported_internal_cap (A:M I) (w:V I) (Z:Finset I) (p q:Law I) {x y δ:ℝ}
    (sy:∀ v z,A v z=A z v) (diag:∀ v,A v v=0) (xp:0<x) (yp:0<y)
    (xw:∀ v,shore w Z v=x*p.w v) (yw:∀ v,shore w Zᶜ v=y*q.w v)
    (mini:∀ Z',insideCost A w Z ≤ insideCost A w Z') (cap:∀ v,row A w v≤δ)
    (v:I) (pos:0<q.w v) : degrees q A v≤δ/(2*y):=by
  have floor:=cut_degree_support A w Z p q sy diag xp yp xw yw mini v pos
  have row:=cap v;rw [shore_degree_sum A w Z p q sy xw yw] at row
  have paid:=mul_le_mul_of_nonneg_left floor xp.le
  have id:x*(y/x*degrees q A v)=y*degrees q A v:=by field_simp
  rw [id] at paid
  apply (le_div_iff₀ (by linarith : 0<2*y)).mpr
  nlinarith only [paid,row]

omit [DecidableEq I] in
theorem capped_charge (q:Law I) (d g:I→ℝ) {c:ℝ} (non:∀ v,0≤g v)
    (cap:∀ v,0<q.w v→ d v≤c) : q.E (fun v=>d v*g v)≤c*q.E g:=by
  rw [←q.scale]
  apply sum_le_sum;intro v _
  rcases eq_or_lt_of_le (q.nn v) with e|h
  · simp [←e]
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cap v h) (non v)) h.le

omit [DecidableEq I] in
theorem exact_degree_root_interior (p q:Law I) (A:I→I→ℝ) (sy:∀ a b,A a b=A b a)
    (bit:∀ a b,A a b=0 ∨ A a b=1) (tri:∀ b v z,A b v*A b z*A v z=0)
    {r:ℝ} (rp:0<r) (d0:∀ v,0≤degrees q A v) (de:E2 q A=r) :
    let τ:=biased q _ r d0 rp de
    let F:=signF A
    p.E (fun a=>τ.E (fun y=>E2 p (fun b c=> A b c*((1+xColor F a y b*xColor F a y c)/2))))=
      p.E (fun b=>degrees p A b*defect q A b)/r := by
  intro τ F
  have sz (a y:I):F a y*F a y=1:=by rcases signed_bit A bit a y with h|h <;> change signF A a y*signF A a y=1 <;> norm_num [h]
  have prod (a y b c:I):xColor F a y b*xColor F a y c=F b y*F c y:=by
    dsimp [xColor];nlinarith only [congrArg (fun u:ℝ=>F b y*F c y*u) (sz a y)]
  have expr (y b c:I):A b c*((1+F b y*F c y)/2)=A b c*((-1/2)*(F b y+F c y)):=by
    have h:=tri y b c;rw [sy y b,sy y c] at h
    change A b c*((1+(2*A b y-1)*(2*A c y-1))/2)=_
    dsimp only [F,signF];nlinarith only [h]
  simp only [prod,Law.const,expr]
  rw [swap_into_E2 τ p]
  have id (b c:I):τ.E (fun y=>A b c*((-1/2)*(F b y+F c y)))=
    (1/(2*r))*(A b c*defect q A b+A b c*defect q A c) := by
    rw [τ.scale,τ.scale,τ.add,biased_sign q A sy rp d0 de b,biased_sign q A sy rp d0 de c];ring
  rw [eq2 p id,E2]
  simp only [Law.scale,Law.add]
  have z:=weighted_end p A sy (defect q A)
  change (_=p.E (fun b=>degrees p A b*defect q A b))∧(_=p.E (fun b=>degrees p A b*defect q A b)) at z
  change (1/(2*r))*(E2 p (fun b c=>A b c*defect q A b)+E2 p (fun b c=>A b c*defect q A c))=_
  rw [z.1,z.2];field_simp;ring
end CheapDiscount
#print axioms CheapDiscount.supported_internal_cap
#print axioms CheapDiscount.exact_degree_root_interior
#print axioms CheapDiscount.capped_charge
