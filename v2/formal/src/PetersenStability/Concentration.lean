import PetersenStability.Degree

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

/-- Section 9, with ordered cut signs, zero weights allowed, and all contact
    deviations taken with the original real weights. -/
theorem concentration (tf : TriangleFree G) (hw : Normalized w)
    (ep : 0≤ε) (eu : ε≤2/100000000000000) (L : Set V)
    (hs : setMass w L≤ setMass w Lᶜ)
    (hc : cutInternalEnergy G w L≤3/100+ε) (hb : 1/50-ε≤ beta G w) :
    let X := restricted w L
    let Y := restricted w Lᶜ
    let a := setMass w L
    let b := setMass w Lᶜ
    2/5-35*ε≤a ∧ a≤2/5+150*ε ∧
    energy G X≤24*ε ∧ |energy G Y-3/100|≤23*ε ∧
    (∀ i,weightedDegree G Y i≤ b/2+520*ε) ∧
    (∑ i,X i*|weightedDegree G Y i-b/2|)≤a*(1150*ε) ∧
    (∑ i,X i*energy G (outside G Y i))≤a*(35*ε) ∧
    (∑ i,Y i*(weightedDegree G X i/a-1/2)^2)≤350*ε ∧
    (∑ i,Y i*|weightedDegree G X i/a-1/2|)≤7000*ε ∧
    (∑ i,Y i*|weightedDegree G Y i-1/10|)≤10000*ε := by
  have p : Near G w (restricted w L) (restricted w Lᶜ) ε (setMass w L) (setMass w Lᶜ) := by
    refine ⟨tf,hw,ep,eu,sides hw L,?_,hs,hc,lower hw hb⟩
    intro i
    by_cases h : i ∈ L <;> simp [restricted,h]
  exact ⟨p.bounds.left,p.bounds.right,p.bounds.small_cost,p.bounds.large_cost,p.trace_bound,
    p.trace_error,p.loss_avg,p.variance,p.column_bound,p.degree_bound⟩

end
end L128.PetersenStability
#print axioms L128.PetersenStability.concentration

