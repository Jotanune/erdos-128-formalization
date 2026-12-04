import Main_FlagMassCell
import Main_CubicDenseHalf
open Finset R3Spectral
namespace SparseHalfSuite.FlagMass
noncomputable section
variable {I : Type} [Fintype I]

/-- A purchase in any subprofile, with proportional completion in its
complement. The cut may itself depend on previously sampled root vertices. -/
theorem square_mass_purchase (A : M I) (sy : symm A) (nn : ∀ i j,0≤A i j)
    (u v : V I) (un : ∀ i,0≤u i) (vn : ∀ i,0≤v i) (law : capacities (fun i=>u i+v i))
    {z K D : ℝ} (kn : 0≤K) (dn : 0≤D) (guard : ∀ m,0≤m → m≤1/2 → massGuard z K D m) :
    let m := ∑ i,u i
    4*m^2*beta A (fun i=>u i+v i)≤energy A u+K*(m-z)^2*form A u v+D*(m-z)^2*energy A v := by
  classical
  intro m
  let w i := u i+v i
  have sum : m+(∑ i,v i)=1 := by rw [←law.2,sum_add_distrib]
  have m0 : 0≤m := sum_nonneg (fun i _=>un i)
  have form0 (s t : V I) (sn : ∀ i,0≤s i) (tn : ∀ i,0≤t i) : 0≤form A s t :=
    sum_nonneg (fun i _=>mul_nonneg (sn i) (sum_nonneg (fun j _=>mul_nonneg (nn i j) (tn j))))
  have f0 : 0≤form A u v := form0 u v un vn
  have eu : 0≤energy A u := div_nonneg (form0 u u un un) (by norm_num)
  have ev : 0≤energy A v := div_nonneg (form0 v v vn vn) (by norm_num)
  have cpos := mul_nonneg (mul_nonneg kn (sq_nonneg (m-z))) f0
  have dpos := mul_nonneg (mul_nonneg dn (sq_nonneg (m-z))) ev
  by_cases large : 1/2≤m
  · have mp : 0<m := by linarith only [large]
    let t := 1/(2*m)
    have t0 : 0≤t := by dsimp [t];positivity
    have t1 : t≤1 := (div_le_one (by positivity)).mpr (by linarith only [large])
    have tm : t*m=1/2 := by dsimp [t];field_simp;ring
    have half : (fun i=>t*u i)∈halves w := by
      refine ⟨fun i=>⟨mul_nonneg t0 (un i),(mul_le_of_le_one_left (un i) t1).trans (le_add_of_nonneg_right (vn i))⟩,?_⟩
      rw [←mul_sum];exact tm
    have low := beta_le (A:=A) law half
    change beta A w≤R4Rounding.cost A (fun i=>t*u i) at low
    rw [R4Rounding.costScale] at low
    have eq : 4*m^2*t^2=1 := by calc
      _=4*(t*m)^2 := by ring
      _=1 := by rw [tm];norm_num
    have b := mul_le_mul_of_nonneg_left low (show 0≤4*m^2 by positivity)
    linarith only [b,congrArg (fun s : ℝ=>s*energy A u) eq,cpos,dpos]
  · have yp : 0<1-m := by linarith only [lt_of_not_ge large]
    let t := (1/2-m)/(1-m)
    have t0 : 0≤t := div_nonneg (by linarith only [lt_of_not_ge large]) yp.le
    have t1 : t≤1 := (div_le_one yp).mpr (by linarith)
    have tm : t*(1-m)=1/2-m := div_mul_cancel₀ _ yp.ne'
    have half : (fun i=>1*u i+t*v i)∈halves w := by
      refine ⟨fun i=>⟨add_nonneg (by simpa only [one_mul] using un i) (mul_nonneg t0 (vn i)),?_⟩,?_⟩
      · change 1*u i+t*v i≤u i+v i;rw [one_mul];exact add_le_add_left (mul_le_of_le_one_left (vn i) t1) _
      · simp only [one_mul,sum_add_distrib,←mul_sum]
        rw [show (∑ i,v i)=1-m by linarith only [sum]]
        change m+t*(1-m)=_;linarith only [tm]
    have low := beta_le (A:=A) law half
    change beta A w≤R4Rounding.cost A (fun i=>1*u i+t*v i) at low
    rw [R4Rounding.splitCost A sy] at low
    simp only [one_pow,one_mul] at low
    obtain ⟨c,d⟩ := guard m m0 (le_of_not_ge large)
    have cm : 4*m^2*t≤K*(m-z)^2 := by
      apply le_of_mul_le_mul_right (a:=1-m) _ yp
      calc 4*m^2*t*(1-m)=4*m^2*(1/2-m) := by rw [mul_assoc,tm]
           _≤_ := c.trans_eq (by ring)
    have dm : 4*m^2*t^2≤D*(m-z)^2 := by
      apply le_of_mul_le_mul_right (a:=(1-m)^2) _ (sq_pos_of_pos yp)
      calc 4*m^2*t^2*(1-m)^2=4*m^2*(1/2-m)^2 := by rw [mul_assoc,←mul_pow,tm]
           _≤_ := d.trans_eq (by ring)
    have unit : 4*m^2≤1 := by nlinarith only [mul_nonneg (show 0≤1/2-m by linarith only [lt_of_not_ge large]) (show 0≤1/2+m by linarith only [m0])]
    linarith only [mul_le_mul_of_nonneg_left low (show 0≤4*m^2 by positivity),
      mul_le_mul_of_nonneg_right cm f0,mul_le_mul_of_nonneg_right dm ev,mul_le_mul_of_nonneg_right unit eu]
end
end SparseHalfSuite.FlagMass
#print axioms SparseHalfSuite.FlagMass.square_mass_purchase
