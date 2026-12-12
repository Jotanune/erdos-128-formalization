import ThirdBernstein
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Rim
noncomputable section

def matched (j k : ℝ):=k*(1-3*(k-j))/12
def whole (j k : ℝ):=(1/3-j)*(1/3-k)/2

variable {a b c : ℝ}

theorem matched_upper (h : b≤c) (p : 0≤c) : matched b c≤c/12:=by
  unfold matched
  nlinarith only [mul_nonneg p (sub_nonneg.mpr h)]

theorem whole_bound (ab : a≤b) (bc : b≤c) (low : b+c<1/3)
    (wide : 2/5<a+b+c) : whole b c<1/50 := by
  have cap : 0≤2/3-b-c:=by linarith
  have thin : 2/3-b-c<2/5:=by linarith
  unfold whole
  nlinarith only [sq_nonneg (b-c),mul_pos (sub_pos.mpr thin)
    (show 0<2/5+(2/3-b-c) from by linarith)]

theorem matched_bound (ab : a≤b) (bc : b≤c) (p : 0≤c)
    (upper : a+b+c<18/25) : matched a c<1/50 := by
  rcases lt_or_ge c (6/25) with small|large
  · linarith only [matched_upper (ab.trans bc) p,small]
  have low : 0≤9*c-2:=by linarith
  have sign:=mul_nonneg low (sub_nonneg.mpr (ab.trans bc))
  unfold matched
  nlinarith only [sign,upper,ab]

/-- Every large cyclic component gives a strict purchase, including
the boundary where the alternating and paired choices are tied. -/
theorem exclusion (ab : a≤b) (bc : b≤c) (p : 0≤c) (cap : a+b+c≤4/5)
    (spread : c-a<2/15)
    (paired₁ : 1/3≤b+c → 1/50≤matched b c)
    (paired₂ : 1/3≤a+c → 1/50≤matched a c)
    (all : b+c<1/3 → 2/5<a+b+c → 1/50≤whole b c)
    (exterior : 18/25≤a+b+c → 1/50≤(1-(a+b+c))^2/36+c*(1-(a+b+c))/4) :
    a+b+c≤2/5 ∧ b+c<1/3 := by
  rcases lt_or_ge (b+c) (1/3) with low|high
  · refine ⟨le_of_not_gt (fun big=>(all low big).not_gt (whole_bound ab bc low big)),low⟩
  have large : 6/25≤c:=by linarith only [paired₁ high,matched_upper bc p]
  have pos : 1/3≤a+c:=by linarith only [large,spread]
  have bill:=paired₂ pos
  rcases lt_or_ge (a+b+c) (18/25) with small|big
  · exact False.elim (bill.not_gt (matched_bound ab bc p small))
  let t:=1-(a+b+c)
  have lower : 1/5≤t:=by unfold t;linarith
  have above : t≤7/25:=by unfold t;linarith
  have d : upper t c<6/25:=(strict (c:=c) lower above).resolve_left (exterior big).not_gt
  unfold matched at bill
  unfold upper t at d
  exfalso
  nlinarith only [bill,d,mul_nonneg p (sub_nonneg.mpr ab)]

theorem circle_budget {u s q α : ℝ} (pos : 0≤u) (pq : 0≤q)
    (cap : s≤1) (alpha : α<2/5) (edges : u≤(s/3+α*(1-s))/2)
    (square : q≤(2/5)*s) (off : s=1 → q<(2/5)*s) :
    (u+q/12)^2/2<1/50 := by
  have strict : u+q/12<1/5:=by
    rcases cap.eq_or_lt with full|under
    · have e:=off full
      rw [full] at edges e
      linarith only [edges,e]
    · linarith only [edges,square,mul_lt_mul_of_pos_right alpha (sub_pos.mpr under)]
  nlinarith only [mul_pos (sub_pos.mpr strict)
    (show 0<1/5+(u+q/12) from by linarith only [pos,pq])]

end
end SparseHalfSuite.Graphon.Third.Rim
#print axioms SparseHalfSuite.Graphon.Third.Rim.matched_upper
#print axioms SparseHalfSuite.Graphon.Third.Rim.whole_bound
#print axioms SparseHalfSuite.Graphon.Third.Rim.matched_bound
#print axioms SparseHalfSuite.Graphon.Third.Rim.exclusion
#print axioms SparseHalfSuite.Graphon.Third.Rim.circle_budget
