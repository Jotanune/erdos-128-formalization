import Main_DensityPurchasesQuota
import Main_DensityPurchasesJoin
open Finset R3Spectral
namespace SparseHalfSuite.DensityWindow
open Cuts CubicLaw
noncomputable section
variable {I : Type} [Fintype I]

theorem scale_form_right (A : M I) (f g : V I) (t : ℝ) :
    form A f (fun i=>t*g i)=t*form A f g := by
  unfold form row
  simp_rw [mul_left_comm _ t,←mul_sum]
  rw [mul_sum];apply sum_congr rfl;intro i _;ring

theorem independent_fill (A : M I) (sy : symm A) {w : V I} (hw : capacities w) (z d : V I)
    (z0 : ∀ i,0≤z i) (d0 : ∀ i,0≤d i) {t : ℝ} (t0 : 0≤t) (dind : energy A d=0)
    (space : ∀ i,z i+t*d i≤w i) (half : (∑ i,z i)+t*(∑ i,d i)=1/2) :
    beta A w≤energy A z+t*form A z d := by
  classical
  have box : (fun i=>z i+t*d i)∈halves w := by
    refine ⟨fun i=>⟨add_nonneg (z0 i) (mul_nonneg t0 (d0 i)),space i⟩,?_⟩
    simpa only [sum_add_distrib,←mul_sum] using half
  have cost:=R4Rounding.splitCost A sy z d 1 t
  change energy A (fun i=>1*z i+t*d i)=1^2*energy A z+t^2*energy A d+1*t*form A z d at cost
  exact (beta_le hw box).trans_eq (by simpa only [one_mul,one_pow,dind,mul_zero,add_zero] using cost)

theorem residual_invoices (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w)
    (X D r : V I) (x0 : ∀ i,0≤X i) (d0 : ∀ i,0≤D i) (law : capacities r)
    {x a n h s : ℝ} (xp : (∑ i,X i)=x) (am : (∑ i,D i)=a)
    (split : ∀ i,w i=X i+D i+n*r i) (ind : energy A D=0)
    (xh : x+h=1/2) (asum : a+s=1/2) (res : n=s+h) (hp : 0<h) (sp : 0<s) (room : h≤a) :
    let b:=beta A w
    let J:=n^2*energy A r
    let j:=J+n*form A D r
    let u:=energy A X
    let z:=form A X D
    let C:=z+n*form A X r
    ∃ d v : ℝ, 0≤d ∧ h/n*(1-h/n)-1/48≤v ∧ (v/11)*(J-n^2/30)≤d ∧
       b≤j-h*(j-J)/a ∧ b+d≤j*s/n-h*J*s/n^2 ∧ b≤u+h*z/a ∧ b+d≤u+(h/n)^2*J+h*(C-z)/n := by
  classical
  intro b J j u z C
  have np : 0<n:=by linarith
  have ap:=hp.trans_le room
  have t0:=div_nonneg hp.le np.le
  have t1 : h/n≤1:=(div_le_one np).mpr (by linarith)
  have f0:=div_nonneg hp.le ap.le
  have f1 : h/a≤1:=(div_le_one ap).mpr room
  obtain ⟨v,v0,vlow,quota⟩:=residual_quota A tf r law t0 t1
  let d:=n^2*(v/11)*max 0 (energy A r-1/30)
  have dd : (v/11)*(J-n^2/30)≤d := by
    have le:=mul_le_mul_of_nonneg_left (le_max_right 0 (energy A r-1/30)) (by positivity : 0≤n^2*(v/11))
    dsimp [J,d];nlinarith only [le]
  refine ⟨d,v,by dsimp [d];positivity,vlow,dd,?_,?_,?_,?_⟩
  · let R (i : I):=n*r i
    have cr : energy A R=J:=R4Rounding.costScale A r n
    have line : form A R D=n*form A D r := (form_symm tf.symmetry R D).trans (scale_form_right A D r n)
    have pay:=independent_fill A tf.symmetry hw R D (fun i=>mul_nonneg np.le (law.1 i)) d0
      (sub_nonneg.mpr f1) ind (fun i=>by rw [split];dsimp [R];nlinarith only [x0 i,mul_nonneg f0 (d0 i)])
      (by dsimp [R];rw [←mul_sum,law.2,mul_one,am];rw [sub_mul,one_mul,div_mul_cancel₀ _ ap.ne'];linarith only [res,asum])
    rw [cr,line] at pay
    exact pay.trans_eq (by dsimp [j];field_simp;ring)
  · have comp:=complement_quota tf.symmetry law quota
    have pay:=fixed_quota A tf.symmetry hw D r np.le d0
      (fun i=>by rw [split];linarith only [x0 i])
      (show (∑ i,D i)+n*(1-h/n)=1/2 by rw [am,mul_sub,mul_one,show n*(h/n)=h by field_simp];linarith only [res,asum])
      comp
    rw [ind,zero_add] at pay
    change b+d≤_
    calc
      _ ≤ n*(1-h/n)*form A D r+n^2*((1-2*(h/n))*energy A r+((h/n)^2*energy A r-v/11*max 0 (energy A r-1/30)))+d := add_le_add_right pay _
      _ = _ := by dsimp [j,J,d];field_simp;rw [res];ring
  · have pay:=independent_fill A tf.symmetry hw X D x0 d0 f0 ind
      (fun i=>by rw [split];linarith only [mul_le_of_le_one_left (d0 i) f1,mul_nonneg np.le (law.1 i)])
      (by rw [xp,am,div_mul_cancel₀ _ ap.ne'];exact xh)
    exact pay.trans_eq (by dsimp [u,z];ring)
  · have pay:=fixed_quota A tf.symmetry hw X r np.le x0 (fun i=>by rw [split];linarith only [d0 i])
      (show (∑ i,X i)+n*(h/n)=1/2 by rw [xp,show n*(h/n)=h by field_simp];exact xh) quota
    calc
      _ ≤ energy A X+n*(h/n)*form A X r+n^2*((h/n)^2*energy A r-v/11*max 0 (energy A r-1/30))+d := add_le_add_right pay _
      _ = _ := by dsimp [u,z,C,J,d];field_simp;ring

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.scale_form_right
#print axioms SparseHalfSuite.DensityWindow.independent_fill
#print axioms SparseHalfSuite.DensityWindow.residual_invoices
