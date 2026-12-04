import Main_DensityBernstein
namespace SparseHalfSuite.DensityWindow
noncomputable section

theorem eliminate {a h n s y b u j J C z d : ℝ} (hp : 0<h) (sp : 0<s)
    (room : h≤a) (half : a+s=1/2) (res : n=s+h) (shore : y=a+n)
    (p1 : b≤j-h*(j-J)/a) (p2 : b+d≤j*s/n-h*J*s/n^2)
    (e1 : b≤u+h*z/a) (e2 : b+d≤u+(h/n)^2*J+h*(C-z)/n) :
    let G := y+h+h^2/s
    2*b*G+2*n^2*d/s≤j ∧ b*G+j/2+n^2*d/s≤y*(u+j)+h*C := by
  intro G
  have ap:=hp.trans_le room
  have np : 0<n:=by linarith
  have g : G*s=a*s+n^2 := by dsimp [G];field_simp;rw [shore,res];ring
  have pa : b*(a*s)≤j*a*s-h*(j-J)*s := (mul_le_mul_of_nonneg_right p1
    (mul_nonneg ap.le sp.le)).trans_eq (by field_simp;ring)
  have pr : (b+d)*n^2≤j*s*n-h*J*s := (mul_le_mul_of_nonneg_right p2
    (sq_nonneg n)).trans_eq (by field_simp;ring)
  have ea : b*a≤u*a+h*z := (mul_le_mul_of_nonneg_right e1 ap.le).trans_eq (by field_simp)
  have er : (b+d)*n≤u*n+h^2*J/n+h*(C-z) := (mul_le_mul_of_nonneg_right e2 np.le).trans_eq (by field_simp;ring)
  have upper : h*J/n≤j-(b+d)*n/s := by
    apply le_of_mul_le_mul_right (a:=s*n) _ (mul_pos sp np)
    rw [show h*J/n*(s*n)=h*J*s by field_simp;ring,
        show (j-(b+d)*n/s)*(s*n)=j*s*n-(b+d)*n^2 by field_simp;ring]
    linarith only [pr]
  have mass : a+n=h+1/2 := by linarith only [half,res]
  constructor
  · apply le_of_mul_le_mul_right (a:=s) _ sp
    rw [add_mul,mul_assoc,g,div_mul_cancel₀ _ sp.ne']
    have same : j*a*s+j*s*n-h*j*s=j*s/2 := by linear_combination j*s*mass
    nlinarith only [pa,pr,same]
  · have hu:=mul_le_mul_of_nonneg_left upper hp.le
    rw [show h*(h*J/n)=h^2*J/n by ring] at hu
    have total : b*(a+n)+d*n≤u*(a+n)+h*C+h^2*J/n := by linarith only [ea,er]
    have budget : b*(a+n)+d*n≤u*(a+n)+h*C+h*(j-(b+d)*n/s) := by linarith only [total,hu]
    have identity : b*G+j/2+n^2*d/s-(y*(u+j)+h*C)=
        b*(a+n)+d*n-(u*(a+n)+h*C+h*(j-(b+d)*n/s)) := by
      dsimp [G];rw [shore,res,show a=1/2-s by linarith only [half]];field_simp;ring
    linarith only [budget,identity]

theorem residual_lower {a h b B G j J : ℝ} (hp : 0<h) (room : h≤a)
    (pay : b≤j-h*(j-J)/a) (upper : j/2≤B-b*G) :
    2*(1-a/h)*(B-b*G)+a*b/h≤J := by
  have ap:=hp.trans_le room
  have pa : b*a≤j*a-h*(j-J) := (mul_le_mul_of_nonneg_right pay ap.le).trans_eq (by field_simp)
  have small := mul_le_mul_of_nonpos_left (show j≤2*(B-b*G) by linarith only [upper]) (sub_nonpos.mpr room)
  apply le_of_mul_le_mul_right (a:=h) _ hp
  have bill : (2*(1-a/h)*(B-b*G)+a*b/h)*h=2*(h-a)*(B-b*G)+a*b := by field_simp
  rw [bill];nlinarith only [pa,small]

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.eliminate
#print axioms SparseHalfSuite.DensityWindow.residual_lower
