import RootBias
namespace CheapCutTwoRoots
variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem signed_bit (A:I→I→ℝ) (bit:∀ v z,A v z=0 ∨ A v z=1) (v z:I) :
    signF A v z=1 ∨ signF A v z= -1 := by rcases bit v z with h|h <;> norm_num [signF,h]

theorem swap_into_E2 (p q:Law I) (f:I→I→I→ℝ) :
    p.E (fun b=>E2 q (f b))=E2 q (fun v z=>p.E (fun b=>f b v z)) := by
  unfold E2
  rw [p.swapE q (fun b v=>q.E (f b v))]
  apply q.cong;intro v;exact p.swapE q (fun b z=>f b v z)

theorem graph_trace (p q:Law I) (A:I→I→ℝ) (sy:∀ v z,A v z=A z v)
    (bit:∀ v z,A v z=0 ∨ A v z=1) (tr:∀ b v z,A b v*A b z*A v z=0)
    {r ε:ℝ} (rp:0<r) (density:E2 q A=r) (dev:q.E (fun v=>|degrees q A v-r|)≤ε) :
    let D:=p.E (defect q A)
    2*r-4*D-(8*D+ε)/r ≤ E2 q (fun v z=>corr p.w (signF A) v z^2) := by
  intro D
  let F:=signF A
  let J:=corr p.w F
  have two b v:=signed_bit A bit b v
  have jbound v z:|J v z|≤1 := by
    apply (p.abs_le _).trans
    apply le_of_eq
    calc
      _=p.E (fun _=>1) := p.cong fun b=>by
        change |signF A b v*signF A b z|=1
        rcases two b v with h|h <;> rcases two b z with k|k <;> simp [h,k]
      _=1 := p.const 1
  have tri v t z:1-J v z≤(1+J v t)+(1+J t z) := by
    have pay:=p.mono (fun b=>parity_cost (two b v) (two b t) (two b z))
    simp only [Law.add,Law.const,Law.sub] at pay;exact pay
  have pay b v z : A v z*(1+F b v*F b z)=2*(A v z*(1-A b v-A b z)) := by
    change A v z*(1+(2*A b v-1)*(2*A b z-1))=_
    nlinarith only [tr b v z]
  have atsite v z : A v z*(1+J v z)=p.E (fun b=>2*(A v z*(1-A b v-A b z))) := by
    change A v z*(1+p.E (fun b=>F b v*F b z))=_
    calc
      _=p.E (fun b=>A v z*(1+F b v*F b z)) := by rw [p.scale,p.add,p.const]
      _=_ := p.cong (fun b=>pay b v z)
  have bill:E2 q (fun v z=>A v z*(1+J v z))=2*D := by
    rw [eq2 q atsite,←swap_into_E2 p q (fun b v z=>2*(A v z*(1-A b v-A b z)))]
    simp only [E2_scale,Law.scale];rfl
  have tri' v t z:A v t*A t z*A v z=0 := by
    have h:=tr v t z
    calc
      _=A v t*A v z*A t z := by ring
      _=0:=h
  exact trace_bound q A J sy bit tri' jbound tri rp density bill dev
end CheapCutTwoRoots
#print axioms CheapCutTwoRoots.graph_trace


