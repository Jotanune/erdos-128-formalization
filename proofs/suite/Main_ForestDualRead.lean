import Main_ForestExactLedger
import Main_ForestSiteDomain
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section

structure ForestRow where
  B : ℝ
  K : ℝ
  a : ℝ
  e : ℝ
  N : ℝ

def CellBounds (q k h t C αy d W : ℝ) : Prop :=
  0≤d ∧ d≤αy/2 ∧ 0≤W ∧ W≤1 ∧ d≤h*W ∧ h*W+d≤αy ∧
  d*h*W≤d*(h-t)+C*max 0 (q-d)-k*(max 0 (q-d))^2

def ForestRow.majorant (row : ForestRow) (obs : ℝ→ℝ→ℝ) (r L q k p s h t C αy U : ℝ) : Prop :=
  0≤row.B ∧ 0≤row.K ∧ 0≤row.N ∧ ∀ d W,CellBounds q k h t C αy d W →
  let v := d-r
  let w := max 0 (q-d)
  let H := (s-2*k*p)*w-k*w^2
  obs d W+row.a*v+row.e*(W-L)+row.B*(H-v^2)-(row.K*(if 1/2<W then d else 0))+
    row.N*(d*(h*W)-t*d+C*w-k*w^2)≤U

variable {I : Type} [Fintype I] [DecidableEq I]

theorem priced_cell_majorant (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (xn : ∀ i,0≤X i)
    (law : capacities ν) {x y T t αy : ℝ} (xp : 0<x) (yp : 1/2<y)
    (mx : ∑ i,X i=x) (total : x+y=1) (bad : T≤beta A (fun i=>X i+y*ν i))
    (endpt : t≤((T-energy A X)/y^2)/(1-1/(2*y))) (z : ForestRow) (f : ℝ→ℝ→ℝ) (U : ℝ) :
    let p := 1/(2*y)
    let q := 1-p
    let k := 4*T
    let d := row A ν
    let W i := row A X i/x
    let r := average ν d
    let L := average ν W
    let μ := energy A ν
    let s := (μ-k*p^2)/q
    let h := x/y
    let C := (h*L+μ-t-k*p^2)/p
    (∀ i,0<ν i → 0≤W i ∧ W i≤1 ∧ 0≤d i ∧ d i≤h*W i ∧ d i+h*W i≤αy ∧ d i≤αy/2) →
    z.majorant f r L q k p s h t C αy U →
    average ν (fun i=>f (d i) (W i))≤U+z.B*(r*(s-r))+z.K*μ := by
  intro p q k d W r L μ s h C box bound
  obtain ⟨B0,K0,N0,point⟩:=bound
  obtain ⟨tail,variance,slack⟩:=forest_site_ledger A tf X ν xn law xp yp mx total bad endpt
  let w i := max 0 (q-d i)
  let H i := (s-2*k*p)*w i-k*(w i)^2
  let Z i := d i*(h*W i)-t*d i+C*w i-k*(w i)^2
  apply dual_budget ν law d W H Z _ r L (s-r) μ z.B z.K z.a z.e z.N U B0 K0 N0 rfl rfl variance
    (high_price_budget A tf X ν xn law mx xp) slack
  intro i hi
  obtain ⟨w0,w1,d0,flip,tot,half⟩:=box i hi
  exact point _ _ ⟨d0,half,w0,w1,flip,(add_comm _ _).trans_le tot,tail i⟩

omit [DecidableEq I] in
theorem centered_residual_identity (ν d W : V I) (law : capacities ν) :
    let r := average ν d
    let L := average ν W
    average ν (fun i=>d i*(1/2-W i))=r*(1/2-L)+average ν (fun i=>-(d i-r)*(W i-L)) := by
  intro r L
  have one i : ν i*(d i*(1/2-W i))-ν i*(-(d i-r)*(W i-L))=
      (1/2-L)*(ν i*d i)-r*(ν i*W i)+(r*L)*ν i := by ring
  change (∑ i,ν i*(d i*(1/2-W i)))=r*(1/2-L)+∑ i,ν i*(-(d i-r)*(W i-L))
  apply sub_eq_iff_eq_add.mp
  rw [←sum_sub_distrib];simp only [one,sum_add_distrib,sum_sub_distrib,←mul_sum,law.2,mul_one]
  change (1/2-L)*r-r*L+r*L=r*(1/2-L);ring
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.priced_cell_majorant
#print axioms SparseHalfSuite.Cuts.centered_residual_identity
