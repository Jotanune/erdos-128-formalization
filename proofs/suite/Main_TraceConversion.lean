import Main_TraceCuts
namespace SparseHalfSuite.Cuts
noncomputable section

/-- Eliminate the residual energy and the crossed field using the same four physical purchases. -/
theorem four_purchases {a h n s y B u j J C z : ℝ} (hp : 0<h) (sp : 0<s)
    (room : h≤a) (half : a+s=1/2) (res : n=s+h) (shore : y=a+n) (J0 : 0≤J)
    (buy : ∀ p q : ℝ,0≤p → p≤1 → 0≤q → q≤1 → p*a+q*n=1/2 →
      B≤q^2*J+p*q*(j-J) ∧ B≤u+(1-q)^2*J+(1-p)*(1-q)*(j-J)+(1-p)*z+(1-q)*(C-z)) :
    let G := y+h+h^2/s
    2*B*G≤j ∧ 2*B*G≤y*(u+j)+h*C ∧ B*(1+h/s)≤j := by
  have ap : 0<a := hp.trans_le room
  have np : 0<n := by linarith
  have da : h/a≤1 := (div_le_one ap).mpr room
  have sn : s/n≤1 := (div_le_one np).mpr (by linarith)
  have quota : (1-h/a)*a+n=1/2 := by rw [sub_mul,one_mul,div_mul_cancel₀ _ ap.ne'];linarith
  obtain ⟨b1,c1⟩ := buy (1-h/a) 1 (by linarith) (by linarith [div_nonneg hp.le ap.le]) zero_le_one le_rfl (by simpa using quota)
  obtain ⟨b2,c2⟩ := buy 1 (s/n) zero_le_one le_rfl (div_nonneg sp.le np.le) sn (by rwa [one_mul,div_mul_cancel₀ _ np.ne'])
  have P1 : B≤j-h*(j-J)/a := b1.trans_eq (by field_simp;ring)
  have P2 : B≤j*s/n-h*J*s/n^2 := b2.trans_eq (by field_simp;rw [res];ring)
  have E1 : B≤u+h*z/a := c1.trans_eq (by ring)
  have E2 : B≤u+(h/n)^2*J+h*(C-z)/n := c2.trans_eq (by field_simp;rw [res];ring)
  let G := y+h+h^2/s
  have g : G*s=a*s+n^2 := by dsimp [G];field_simp;rw [shore,res];ring
  have p := mul_le_mul_of_nonneg_right P1 (mul_nonneg ap.le sp.le)
  have pq := mul_le_mul_of_nonneg_right P2 (sq_nonneg n)
  have p' : B*(a*s)≤j*a*s-h*(j-J)*s := p.trans_eq (by field_simp;ring)
  have pq' : B*n^2≤j*s*n-h*J*s := pq.trans_eq (by field_simp;ring)
  have budget : 2*B*G≤j := by
    apply le_of_mul_le_mul_right (a:=s) _ sp
    rw [mul_assoc,g];have sum : (a+n-h)=1/2 := by linarith
    nlinarith only [p',pq',show j*a*s+j*s*n-h*j*s=j*s/2 by linear_combination j*s*sum]
  have e1 := mul_le_mul_of_nonneg_right E1 ap.le
  have e2 := mul_le_mul_of_nonneg_right E2 np.le
  have e1' : B*a≤u*a+h*z := e1.trans_eq (by field_simp)
  have e2' : B*n≤u*n+h^2*J/n+h*(C-z) := e2.trans_eq (by field_simp;ring)
  have upper : h*J/n≤j-B*n/s := by
    apply le_of_mul_le_mul_right (a:=s*n) _ (mul_pos sp np)
    rw [show h*J/n*(s*n)=h*J*s by field_simp;ring,
      show (j-B*n/s)*(s*n)=j*s*n-B*n^2 by field_simp;ring]
    linarith only [pq']
  have line : B*G+j/2≤y*(u+j)+h*C := by
    have hu := mul_le_mul_of_nonneg_left upper hp.le
    have id : h*(h*J/n)=h^2*J/n := by ring
    rw [id] at hu
    have id2 : B*G=B*y+B*h*n/s := by dsimp [G];rw [res];field_simp;ring
    rw [id2,shore]
    have mass : a+n=h+1/2 := by linarith only [half,res]
    have base : B*(a+n)≤u*(a+n)+h*C+h^2*J/n := by linarith only [e1',e2']
    calc B*(a+n)+B*h*n/s+j/2 ≤ (u*(a+n)+h*C+h^2*J/n)+B*h*n/s+j/2 := by linarith only [base]
         _ ≤ (u*(a+n)+h*C+h*(j-B*n/s))+B*h*n/s+j/2 := by linarith only [hu]
         _ = (a+n)*(u+j)+h*C := by linear_combination -j*mass
  have single : B*(1+h/s)≤j := by
    have non := mul_nonneg (mul_nonneg hp.le J0) sp.le
    apply le_of_mul_le_mul_right (a:=s*n) _ (mul_pos sp np)
    have id : B*(1+h/s)*(s*n)=B*n^2 := by rw [res];field_simp;ring
    rw [id];nlinarith only [pq',non]
  exact ⟨budget,by linarith only [budget,line],single⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.four_purchases
