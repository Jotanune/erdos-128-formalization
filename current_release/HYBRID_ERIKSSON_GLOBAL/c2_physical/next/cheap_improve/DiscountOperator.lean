import RootMean

open Finset CheapCutTwoRoots
namespace CheapDiscount
variable {I J : Type} [Fintype I] [Fintype J]

def forward (p : Law I) (F : I→J→ℝ) (h : I→ℝ) (z : J) : ℝ := p.E (fun b=>F b z*h b)
def backward (q : Law J) (F : I→J→ℝ) (v : J→ℝ) (b : I) : ℝ := q.E (fun z=>F b z*v z)

theorem adj (p : Law I) (q : Law J) (F : I→J→ℝ) (h : I→ℝ) (v : J→ℝ) :
    q.E (fun z=>forward p F h z*v z)=p.E (fun b=>h b*backward q F v b) := by
  calc
    _=q.E (fun z=>p.E (fun b=>(F b z*h b)*v z)) := q.cong (fun z=>(p.scaleR _ _).symm)
    _=p.E (fun b=>q.E (fun z=>(F b z*h b)*v z)) := q.swapE p _
    _=_ := p.cong fun b=>by
      unfold backward
      rw [←q.scale]
      apply q.cong;intro z;ring

theorem contract (p : Law I) (q : Law J) (F : I→J→ℝ) (bound : ∀ b z,(F b z)^2≤1) (h : I→ℝ) :
    q.E (fun z=>(forward p F h z)^2)≤p.E (fun b=>(h b)^2) := by
  apply (q.mono (g:=fun _=>p.E (fun b=>(h b)^2)) _).trans_eq (q.const _)
  intro z
  apply (p.sq_mean (fun b=>F b z*h b)).trans
  apply p.mono;intro b
  rw [mul_pow];exact mul_le_of_le_one_left (sq_nonneg _) (bound b z)

/-- The factor 4/27 for any signed kernel between finite probability spaces, including zero atoms. -/
theorem four_twentyseven (p : Law I) (q : Law J) (F : I→J→ℝ) (bound : ∀ b z,(F b z)^2≤1) :
    let M:=forward p F (fun _=>1)
    let θ:=backward q F M
    q.E (fun z=>(forward p F (fun b=>1-θ b) z)^2)≤4/27 := by
  intro M θ
  let R:=forward p F θ
  have E1 : q.E (fun z=>M z^2)=p.E θ := by
    simpa only [M,θ,pow_two,one_mul] using adj p q F (fun _=>1) M
  have E2 : q.E (fun z=>R z*M z)=p.E (fun b=>θ b^2) := by
    simpa only [R,θ,pow_two] using adj p q F θ M
  have U1 z : forward p F (fun b=>θ b-1/3) z=R z-(1/3)*M z := by
    dsimp [R,M,forward]
    simp only [mul_one,mul_sub,Law.sub,Law.scaleR]
    ring
  have U2 z : forward p F (fun b=>1-θ b) z=M z-R z := by
    dsimp [R,M,forward];simp only [mul_sub,mul_one,Law.sub]
  have C:=contract p q F bound (fun b=>θ b-1/3)
  simp only [U1] at C
  have exz (z:J) : (R z-1/3*M z)^2=(R z)^2-(2/3)*(R z*M z)+(1/9)*(M z)^2 := by ring
  have exb (b:I) : (θ b-1/3)^2=(θ b)^2-(2/3)*θ b+1/9 := by ring
  simp only [exz,exb,Law.add,Law.sub,Law.scale,Law.const,E1,E2] at C
  have ex (z:J) : (M z-R z)^2=(R z)^2-2*(R z*M z)+(M z)^2 := by ring
  simp only [U2,ex,Law.add,Law.sub,Law.scale,E1,E2]
  nlinarith only [C,p.sq_mean θ,sq_nonneg (p.E θ-1/3)]

end CheapDiscount
#print axioms CheapDiscount.four_twentyseven

