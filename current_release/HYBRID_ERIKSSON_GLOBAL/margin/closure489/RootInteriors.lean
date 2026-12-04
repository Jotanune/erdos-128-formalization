import RootAdjacencyTrace
namespace CheapCutTwoRoots
variable {I : Type} [Fintype I]

theorem internal_bills (p q:Law I) (A:I→I→ℝ) (sy:∀ v z,A v z=A z v)
    (bit:∀ v z,A v z=0 ∨ A v z=1) (tr:∀ b v z,A b v*A b z*A v z=0) :
    let F:=signF A
    (p.E (fun a=>q.E (fun y=>E2 p (fun b c=> A b c*((1+xColor F a y b*xColor F a y c)/2)))))≤biasH p q A ∧
    (p.E (fun a=>q.E (fun _=>E2 q (fun v z=>A v z*((1+yColor F a v*yColor F a z)/2)))))=p.E (defect q A) := by
  intro F
  have a0 v z : 0≤A v z := by rcases bit v z with h|h <;> simp [h]
  have a1 v z : A v z≤1 := by rcases bit v z with h|h <;> simp [h]
  have expr (a v z:I) : A v z*((1+F a v*F a z)/2)=A v z*(1-A a v-A a z) := by
    change A v z*((1+(2*A a v-1)*(2*A a z-1))/2)=_
    nlinarith only [tr a v z]
  have sz (a y:I) : F a y * F a y=1 := by
    rcases signed_bit A bit a y with h|h <;> change signF A a y*signF A a y=1 <;> norm_num [h]
  have prod (a y b c:I) : xColor F a y b*xColor F a y c=F b y*F c y := by
    dsimp [xColor];nlinarith only [congrArg (fun u:ℝ=>F b y*F c y*u) (sz a y)]
  have exprX (y b c:I) : A b c*((1+F b y*F c y)/2)=A b c*((-1/2)*(F b y+F c y)) := by
    have h:=tr y b c
    rw [sy y b,sy y c] at h
    change A b c*((1+(2*A b y-1)*(2*A c y-1))/2)=A b c*((-1/2)*((2*A b y-1)+(2*A c y-1)))
    nlinarith only [h]
  constructor
  · simp only [prod,Law.const,exprX]
    rw [swap_into_E2 q p]
    let m b:=q.E (F b)
    have price b c : q.E (fun y=>A b c*((-1/2)*(F b y+F c y)))≤(1/2)*(|m b|+|m c|) := by
      rw [q.scale,q.scale,q.add]
      have h:=mul_le_mul_of_nonneg_left (show -(m b+m c)≤|m b|+|m c| by linarith only [neg_le_abs (m b),neg_le_abs (m c)]) (a0 b c)
      nlinarith only [h,mul_le_of_le_one_left (add_nonneg (abs_nonneg (m b)) (abs_nonneg (m c))) (a1 b c)]
    have pass:=lift2 p price
    apply pass.trans_eq
    simp only [E2,Law.scale,Law.add,Law.const]
    change 1/2*(biasH p q A+biasH p q A)=_;ring
  · simp only [yColor,expr,Law.const,defect]
    rfl
end CheapCutTwoRoots
#print axioms CheapCutTwoRoots.internal_bills
