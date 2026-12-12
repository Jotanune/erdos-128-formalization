import Projection.Deposit.Payoff

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

structure Flat where
  scale : ℕ
  baskets : List Basket
def Flat.check (q : Flat) (p : Policy) :=
  let s:=p.chart
  identical (Deposit.scale q.scale p.paper)
    ((1-s.time)*worth s false q.baskets+s.time*worth s true q.baskets)
def Flat.grid (q : Flat) (s : Chart) (b : Bool) :=
  Fork.atM (valueTable s b q.baskets)

open Universal in
theorem Flat.physical {p : Policy} {q : Flat} [Fintype V] {r : ℕ→V}
    (hp : p.passed=true) (hq : q.check p=true) (h : Rooted p.chart G w r) :
    0≤((p.chart.hi:ℝ)-10000*density G w)*
      Fork.form p.chart.stamp.n (p.chart.stamp.law G w r) (q.grid p.chart false)+
      (10000*density G w-p.chart.lo)*
      Fork.form p.chart.stamp.n (p.chart.stamp.law G w r) (q.grid p.chart true) := by
  let s:=p.chart
  let x:=field s G w r
  let a:=value x (worth s false q.baskets)
  let d:=value x (worth s true q.baskets)
  let z:=clock s (density G w)
  have he:0≤(1-z)*a+z*d := by
    have hc:=identical_value (show identical (Deposit.scale q.scale p.paper)
      ((1-s.time)*worth s false q.baskets+s.time*worth s true q.baskets)=true from hq)
      (field s G w r)
    rw [value_scale,value_add,value_mul,value_mul,value_sub,value_one,Rooted.clock_value] at hc
    exact hc ▸ mul_nonneg (by positivity) (Policy.earned hp h)
  have ht:(s.Δ:ℝ)≠0:=by exact_mod_cast s.delta.1.ne'
  have hy:(s.lo:ℝ)+s.Δ=s.hi:=by exact_mod_cast s.delta.2
  have ha:(s.Δ:ℝ)*z=10000*density G w-s.lo:=by unfold z clock;field_simp
  have hb:(s.Δ:ℝ)*(1-z)=s.hi-10000*density G w:=by linarith only [ha,hy]
  have hc:=mul_nonneg (show 0≤2*(s.cost:ℝ)^2*(s.Δ:ℝ) by positivity) he
  rw [grid,grid,h.total,h.total]
  change 0 ≤ ((s.hi:ℝ)-10000*density G w)*(2*(s.cost:ℝ)^2*a)+
      (10000*density G w-s.lo)*(2*(s.cost:ℝ)^2*d)
  rw [←hb,←ha]
  convert hc using 1
  ring

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Flat.physical
