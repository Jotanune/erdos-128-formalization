import Main_ForestExactLedger
import Main_ForestDirectBias
import Main_ForestDirectInterval
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The direct branch constructs its three scalar bounds on one actual
large-shore law, with the mixed-purchase price evaluated anywhere below
its physical value (in particular at the upper cut-cost endpoint). -/
theorem direct_moment_necessities (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (xn : ∀ i,0≤X i)
    (law : capacities ν) {x y T t : ℝ} (xp : 0<x) (yp : 1/2<y)
    (mx : ∑ i,X i=x) (total : x+y=1) (t0 : 0<T) (bad : T≤beta A (fun i=>X i+y*ν i))
    (endpt : t≤((T-energy A X)/y^2)/(1-1/(2*y))) :
    let p := 1/(2*y)
    let q := 1-p
    let k := 4*T
    let d := row A ν
    let W i := row A X i/x
    let r := average ν d
    let μ := energy A ν
    let s := (μ-k*p^2)/q
    let h := x/y
    let C := (h*average ν W+μ-t-k*p^2)/p
    let n := average ν (fun i=>max 0 (q-d i))
    let J := average ν (fun i=>d i*(1/2-W i))
    let P := (μ*max 0 (h/2-t)+max 0 C*n)/h
    (4+k)*n^2+(4*(r-q)-(s-2*k*p))*n≤r*(s-r) ∧
    h*J≤r*(h/2-t)+C*n-k*n^2 ∧
    average ν (fun i=>d i*|2*W i-1|)≤4*P+2*J := by
  intro p q k d W r μ s h C n J P
  have hp : 0<h := div_pos xp (by linarith)
  have k0 : 0≤k := by dsimp [k];positivity
  obtain ⟨site,variance,slack⟩:=forest_site_ledger A tf X ν xn law xp yp mx total bad endpt
  have control := squared_purchase_bounds ν d W law (q:=q) (p:=p) (s:=s) (target:=t) (h:=h) (C:=C) k0 variance slack
  have dn i : 0≤d i := sum_nonneg (fun j _=>mul_nonneg (by rcases tf.entries i j with z|o <;> simp [*]) (law.1 j))
  exact ⟨control.1,control.2,forest_direct_bias ν d W law dn k0 hp site (high_price_budget A tf X ν xn law mx xp)⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.direct_moment_necessities
