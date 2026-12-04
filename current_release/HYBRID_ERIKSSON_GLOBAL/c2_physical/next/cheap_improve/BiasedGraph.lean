import BiasedTrace
import VarianceAndTail

namespace CheapDiscount
open CheapCutTwoRoots
variable {I : Type} [Fintype I]

def missing (p q:Law I) (A:I→I→ℝ) (v:I) :=
  q.E (fun z=>p.E (fun b=>A v z*(1-A b v-A b z)))

theorem missing_bounds (p q:Law I) (A:I→I→ℝ) (bit:∀ v z,A v z=0 ∨ A v z=1)
    (tr:∀ b v z,A b v*A b z*A v z=0) (v:I) :
    0≤missing p q A v ∧ missing p q A v≤degrees q A v := by
  have sm (b z:I) : 0≤A v z*(1-A b v-A b z) ∧ A v z*(1-A b v-A b z)≤A v z := by
    have pay:=tr b v z
    rcases bit v z with h|h <;> rcases bit b v with l|l <;> rcases bit b z with k|k <;> norm_num [h,l,k] at *
  constructor
  · exact q.nonneg (fun z=>p.nonneg fun b=>(sm b z).1)
  · exact q.mono (fun z=>(p.mono (fun b=>(sm b z).2)).trans_eq (p.const _))

theorem missing_total (p q:Law I) (A:I→I→ℝ) : q.E (missing p q A)=p.E (defect q A) :=
  (swap_into_E2 p q (fun b v z=>A v z*(1-A b v-A b z))).symm

theorem physical_trace (p q:Law I) (A:I→I→ℝ) (sy:∀ u v,A u v=A v u)
    (bit:∀ v z,A v z=0 ∨ A v z=1) (tr:∀ b v z,A b v*A b z*A v z=0)
    {r:ℝ} (rp:0<r) (non:∀ z,0≤degrees q A z) (density:E2 q A=r) :
    let τ:=biased q _ r non rp density
    let J:=corr p.w (signF A)
    let d:=degrees q A
    2*r^2-12*q.E (fun v=>d v*missing p q A v)≤r*τ.E (fun v=>q.E (fun z=>J v z^2)) := by
  intro τ J d
  have two b v:=signed_bit A bit b v
  have ori v z:J v z=J z v := p.cong fun b=>mul_comm (signF A b v) (signF A b z)
  have parity v t z:1-J v z≤(1+J v t)+(1+J t z) := by
    have h:=p.mono (fun b=>parity_cost (two b v) (two b t) (two b z))
    simp only [Law.add,Law.const,Law.sub] at h;exact h
  have atr v t z:A v t*A t z*A v z=0 := by
    have h:=tr v t z
    calc _=A v t*A v z*A t z := by ring
         _=0:=h
  have res:=biased_trace q A J sy ori bit atr parity
  have ex (b v z:I):A v z*(1+signF A b v*signF A b z)=2*(A v z*(1-A b v-A b z)) := by
    dsimp [signF];nlinarith only [tr b v z]
  have e (v z:I):A v z*(1+J v z)=2*p.E (fun b=>A v z*(1-A b v-A b z)) := by
    calc
      _=p.E (fun b=>A v z*(1+signF A b v*signF A b z)) := by rw [p.scale,p.add,p.const];rfl
      _=_ := by rw [p.cong (fun b=>ex b v z),p.scale]
  have edge : edgeD q A J=2*q.E (fun v=>d v*missing p q A v) := by
    have ee (v z:I):d v*A v z*(1+J v z)=2*(d v*p.E (fun b=>A v z*(1-A b v-A b z))) := by
      rw [mul_assoc,e];ring
    unfold edgeD E2;change q.E (fun v=>q.E (fun z=>d v*A v z*(1+J v z)))=_
    simp only [ee,Law.scale,missing]
  have weighted : r*τ.E (fun v=>q.E (fun z=>J v z^2))=E2 q (fun v z=>d v*J v z^2) := by
    rw [biased_E];unfold E2;simp only [Law.scale]
    field_simp
    rfl
  have rr:=q.sq_mean d
  have rd:q.E d=r:=density
  rw [rd] at rr
  rw [edge] at res
  rw [weighted]
  linarith only [rr,res]

end CheapDiscount
#print axioms CheapDiscount.physical_trace


