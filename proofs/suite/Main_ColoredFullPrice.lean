import Main_ColoredIndependentCover
import Main_ColoredArithmetic
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section

/-- Add the dual prices before rounding on the *physical* laws. The two
smaller-type prices are projected separately. The ceiling is tested only
on pairs consisting of a marked type and its own unmarked parent. -/
theorem simultaneous_dual_price {K M Q R : Type} [Fintype K] [Fintype M] [Fintype Q] [Fintype R]
    (π : V K) (ν : V M) (hw : capacities ν) (owner : M→K)
    (compatible : ∀ h : K→ℝ,average π h=average ν (h ∘ owner))
    (base : Q→V K) (marked : R→V M) (μ : V Q) (η : V R)
    (pos : ∀ i,0≤μ i) (non : ∀ j,0≤η j) (valid : ∀ i,0≤average π (base i))
    (allowed : ∀ j,0≤average ν (marked j)) (squares proj : V K)
    (sq : 0≤average π squares) (pr : 0≤average π proj)
    (upper : M→ℝ) {ceiling : ℝ} (negative : ceiling<0)
    (rounding : ∀ m,(∑ i,μ i*base i (owner m))+(∑ j,η j*marked j m)+squares (owner m)+proj (owner m)≤upper m)
    (finite_table : ∀ m,upper m≤ceiling) : False := by
  let a k:=∑ i,μ i*base i k
  let b m:=∑ j,η j*marked j m
  have a0 : 0≤average π a:=by
    simp only [a,avg_sum,avg_scale]
    exact sum_nonneg (fun i _=>mul_nonneg (pos i) (valid i))
  have b0 : 0≤average ν b:=by
    simp only [b,avg_sum,avg_scale]
    exact sum_nonneg (fun j _=>mul_nonneg (non j) (allowed j))
  let total:=(a ∘ owner)+b+(squares ∘ owner)+(proj ∘ owner)
  have bill : average ν total≤ceiling:=
    average_cap ν hw total ceiling (fun m _=>(rounding m).trans (finite_table m))
  have grad : 0≤average ν total:=by
    simp only [total,map_add,←compatible]
    exact add_nonneg (add_nonneg (add_nonneg a0 b0) sq) pr
  exact negative.not_ge (grad.trans bill)
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.simultaneous_dual_price
