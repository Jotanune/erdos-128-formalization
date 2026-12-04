import Inertia_InteractionPayment
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C]

def slackMass (w : V I) (p : V C) (l : C→V I) (κ : ℝ) (c : C) (i : I):=w i*(p c*l c i)/κ
def incomingMass (m : C→V I) (J : Finset C) (i : I):=∑ c∈J,m c i
def columnMass (m : C→V I) (c : C):=∑ i,m c i

omit [Fintype I] in
theorem slack_marginal {w : V I} {p : V C} (l : C→V I) {κ : ℝ} (pos : 0<κ)
    (common : ∀ i,mixture l p i=κ) (i : I) : (∑ c,slackMass w p l κ c i)=w i:=by
  simp only [slackMass,div_eq_mul_inv,←sum_mul,←mul_sum]
  have pay : (∑ c,p c*l c i)=κ:=common i
  rw [pay];field_simp

omit [Fintype C] in
theorem bill_total (m : C→V I) (J : Finset C) : (∑ i,incomingMass m J i)=∑ c∈J,columnMass m c:=by
  unfold incomingMass columnMass;rw [sum_comm]

omit [Fintype I] in
theorem sublaw_cap {m : C→V I} {w : V I} (nn : ∀ c i,0≤m c i)
    (cols : ∀ i,(∑ c,m c i)=w i) (J : Finset C) (i : I):incomingMass m J i≤w i:=by
  rw [←cols i];exact sum_le_univ_sum_of_nonneg (fun c=>nn c i)

/-- If every column paying a site forces that site to be full, the restricted
mass is at most the chosen half at every coordinate. -/
theorem sublaw_dominated {m : C→V I} {w f : V I} (nn : ∀ c i,0≤m c i)
    (cols : ∀ i,(∑ c,m c i)=w i) (J : Finset C) (half : f∈halves w)
    (pays : ∀ c∈J,∀ i,0<m c i → f i=w i) (i : I) : incomingMass m J i≤f i:=by
  by_cases full : f i=w i
  · rw [full];exact sublaw_cap nn cols J i
  · apply le_trans _ (half.1 i).1
    exact sum_nonpos (fun c hc=>le_of_not_gt (fun h=>full (pays c hc i h)))

omit [Fintype C] in
theorem half_mass_equality {m : C→V I} {w f : V I} {J : Finset C} (hf : f∈halves w)
    (cap : ∀ i,incomingMass m J i≤f i) (large : 1/2≤∑ c∈J,columnMass m c) :
    f=incomingMass m J := by
  funext i;apply le_antisymm _ (cap i)
  by_contra no
  have lower:=sum_lt_sum (s:=univ) (fun j _=>cap j) ⟨i,mem_univ _,lt_of_not_ge no⟩
  rw [bill_total,hf.2] at lower
  exact lower.not_ge large

theorem interaction_degree [DecidableEq C] {m : C→V I} {w f : V I} (hw : capacities w) (hf : f∈halves w)
    (nn : ∀ c i,0≤m c i) (cols : ∀ i,(∑ c,m c i)=w i) (N : Finset C)
    (outside : ∀ c∉N,∀ i,0<m c i → f i=w i) : 1/2≤∑ c∈N,columnMass m c:=by
  classical
  have h:=sum_le_sum (s:=univ) (fun i _=>sublaw_dominated nn cols (univ \ N) hf
    (fun c hc=>outside c (mem_sdiff.mp hc).2) i)
  rw [bill_total,hf.2] at h
  have mass:(∑ c,columnMass m c)=1:=by rw [←bill_total];simpa [incomingMass,cols] using hw.2
  have union:=sum_sdiff (f:=columnMass m) (subset_univ N)
  linarith only [h,union,mass]

end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.slack_marginal
#print axioms SparseHalfSuite.Balance.bill_total
#print axioms SparseHalfSuite.Balance.sublaw_cap
#print axioms SparseHalfSuite.Balance.sublaw_dominated
#print axioms SparseHalfSuite.Balance.half_mass_equality
#print axioms SparseHalfSuite.Balance.interaction_degree
