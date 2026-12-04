import RootAdjacencyTrace
namespace CheapCutTwoRoots
variable {I : Type} [Fintype I]

def four (p q:Law I) (f:I→I→I→I→ℝ) := p.E (fun a=>q.E (fun y=>p.E (fun b=>q.E (f a y b))))
theorem cross_exchange (p q:Law I) (f:I→I→I→I→ℝ) :
    four p q f=E2 q (fun y z=>p.E (fun b=>p.E (fun a=>f a y b z))) := by
  unfold four E2
  rw [p.swapE q]
  apply q.cong;intro y
  rw [p.double_swap]
  rw [←p.swapE q (fun b z=>p.E (fun a=>f a y b z))]
  apply p.cong;intro b;exact p.swapE q (fun a z=>f a y b z)

theorem cross_cut (p q:Law I) (A:I→I→ℝ) (bit:∀ v z,A v z=0 ∨ A v z=1) :
    let F:=signF A
    four p q (fun a y b z=>A b z*((1+xColor F a y b*yColor F a z)/2)) ≤
      (1+2*biasH p q A-E2 q (fun v z=>corr p.w F v z^2))/4 := by
  intro F
  let mono a y b z:=xColor F a y b*yColor F a z
  have algebra (a y b z:I) : A b z*((1+mono a y b z)/2) =
      (1/4)*(1+F b z+mono a y b z+F b z*mono a y b z) := by dsimp [F,signF,mono,xColor,yColor];ring
  have fs : four p q (fun _ _ b z=>F b z)=p.E (fun b=>q.E (F b)) := by simp only [four,Law.const]
  have signs (b z:I) := signed_bit A bit b z
  have pricing : four p q mono≤biasH p q A := by
    change p.E (fun a=>q.E (fun y=>p.E (fun b=>q.E (fun z=>xColor F a y b*F a z))))≤p.E (fun a=>|q.E (F a)|)
    apply p.mono;intro a
    apply (q.mono (g:=fun _=>|q.E (F a)|) _).trans_eq (q.const _);intro y
    apply (p.mono (g:=fun _=>|q.E (F a)|) _).trans_eq (p.const _);intro b
    rw [q.scale]
    have h : xColor F a y b=1 ∨ xColor F a y b= -1 := by
      change -(signF A b y*signF A a y)=1 ∨ -(signF A b y*signF A a y)= -1
      rcases signs b y with h|h <;> rcases signs a y with k|k <;> norm_num [h,k]
    rcases h with h|h
    · simpa [h] using le_abs_self (q.E (F a))
    · simpa [h] using neg_le_abs (q.E (F a))
  have fourier : four p q (fun a y b z=>F b z*mono a y b z) = -E2 q (fun y z=>corr p.w F y z^2) := by
    rw [cross_exchange]
    have ix y z : p.E (fun b=>p.E (fun a=>F b z*mono a y b z))= -(corr p.w F y z)^2 := by
      change avg p.w (fun b=>avg p.w (fun a=>F b z*(xColor F a y b*yColor F a z)))=_
      simpa only [mul_assoc] using signed_four_cycle p.w F y z
    simp only [ix,E2,Law.neg]
  have cost : four p q (fun a y b z=>A b z*((1+mono a y b z)/2)) =
      (1/4)*(1+four p q (fun _ _ b z=>F b z)+four p q mono+four p q (fun a y b z=>F b z*mono a y b z)) := by
    simp only [four,algebra,Law.scale,Law.add,Law.const]
  have fpay:p.E (fun b=>q.E (F b))≤biasH p q A := p.mono (fun b=>le_abs_self _)
  rw [cost,fs,fourier]
  linarith only [fpay,pricing]
end CheapCutTwoRoots
#print axioms CheapCutTwoRoots.cross_cut

