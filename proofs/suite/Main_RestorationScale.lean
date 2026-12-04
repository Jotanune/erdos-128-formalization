import Main_RestorationPair
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem restoration_parameters {s c t : ℝ} (sp : 0<s) (cn : 0≤c) (small : s+c<1/2)
    (t0 : 0≤t) (top : t≤s/(1-s-2*c)) :
    let m:=1-2*s
    let mt:=1-2*(s+t*c)
    let g:=mt/m
    0<m ∧ 0<g ∧ g≤1 ∧ t≤1 ∧
    0≤(s-t*(1-s-2*c))/(1-s) ∧ 0≤(s+2*t*c)/(1-s) ∧
    1-t-g*(m/(1-s))=(s-t*(1-s-2*c))/(1-s) ∧
    1-g*(m/(1-s))=(s+2*t*c)/(1-s) := by
  intro m mt g
  have den : 0<1-s-2*c := by linarith only [small,sp]
  have s1 : 0<1-s := by linarith only [small,cn]
  have m0 : 0<m := by dsimp [m];linarith only [small,cn]
  have t1 : t≤1 := top.trans ((div_le_one den).mpr (by linarith only [small]))
  have close : t*c≤c := mul_le_of_le_one_left cn t1
  have mt0 : 0<mt := by dsimp [mt];linarith only [close,small]
  refine ⟨m0,div_pos mt0 m0,(div_le_one m0).mpr ?_,t1,div_nonneg ?_ s1.le,div_nonneg ?_ s1.le,?_,?_⟩
  · dsimp [mt,m];linarith only [mul_nonneg t0 cn]
  · exact sub_nonneg.mpr ((le_div_iff₀ den).mp top)
  · linarith only [sp,mul_nonneg t0 cn]
  · dsimp only [g];field_simp [m0.ne',s1.ne'];dsimp [mt];ring
  · dsimp only [g];field_simp [m0.ne',s1.ne'];dsimp [mt];ring

/-- Use the same half and its complement at every admissible scale.
The unpurchased capacity is an explicit nonnegative sum on each site. -/
theorem homothetic_residual (A : M I) (sym : symm A) {w : V I} (hw : capacities w) (u v n h : V I)
    (un : ∀ i,0≤u i) (vn : ∀ i,0≤v i) (nn : ∀ i,0≤n i) (split : ∀ i,w i=u i+v i+n i)
    (entry : ∀ i j,0≤A i j) (stable : energy A (fun i=>u i+v i)=0)
    {s c t U : ℝ} (us : ∑ i,u i=s) (vc : ∑ i,v i=c)
    (sp : 0<s) (small : s+c<1/2) (t0 : 0≤t) (top : t≤s/(1-s-2*c)) :
    let m:=1-2*s
    let g:=(1-2*(s+t*c))/m
    let a i:=u i+t*v i
    let r i:=(m/(1-s))*(v i+n i)
    let k i:=r i-h i
    (∀ i,0≤h i ∧ h i≤r i) → (∑ i,h i)=m/2 → energy A h≤U →
    (fun i=>a i+g*h i)∈halves w ∧ (fun i=>a i+g*k i)∈halves w ∧
    beta A w≤min (g^2*U+g*form A a h) (g^2*(U+energy A r-form A r h)+g*form A a k) := by
  intro m g a r k half quota bill
  have cn : 0≤c := vc ▸ sum_nonneg (fun i _=>vn i)
  obtain ⟨m0,g0,_,t1,rX,rY,X,Y⟩:=restoration_parameters sp cn small t0 top
  change 1-t-g*(m/(1-s))=_ at X;change 1-g*(m/(1-s))=_ at Y
  have reserve i : a i+g*r i≤w i := by
    have pos1 := mul_nonneg (rX.trans_eq X.symm) (vn i)
    have pos2 := mul_nonneg (rY.trans_eq Y.symm) (nn i)
    rw [split];dsimp only [a,r];nlinarith only [pos1,pos2]
  have apos i : 0≤a i := add_nonneg (un i) (mul_nonneg t0 (vn i))
  have aind : energy A a=0 := by
    have mono := energy_mono entry apos (fun i=>add_le_add_left (mul_le_of_le_one_left (vn i) t1) (u i))
    have non := div_nonneg (show 0≤form A a a from sum_nonneg fun i _=>mul_nonneg (apos i)
      (sum_nonneg fun j _=>mul_nonneg (entry i j) (apos j))) (by norm_num : (0:ℝ)≤2)
    exact le_antisymm (mono.trans_eq stable) non
  have rest : (∑ i,(v i+n i))=1-s := by
    have total:=hw.2;simp only [split, sum_add_distrib,us] at total
    rw [sum_add_distrib];linarith only [total]
  have rm : (∑ i,r i)=m := by simp only [r,←mul_sum,rest];field_simp [show 1-s≠0 by linarith only [small,cn]]
  have any (f : V I) (inside : ∀ i,0≤f i ∧ f i≤r i) (mass : ∑ i,f i=m/2) :
      (fun i=>a i+g*f i)∈halves w ∧ energy A (fun i=>a i+g*f i)=g^2*energy A f+g*form A a f := by
    refine ⟨⟨fun i=>⟨add_nonneg (apos i) (mul_nonneg g0.le (inside i).1),
      (add_le_add_left (mul_le_mul_of_nonneg_left (inside i).2 g0.le) _).trans (reserve i)⟩,?_⟩,?_⟩
    · simp only [a,sum_add_distrib,←mul_sum,us,vc,mass];dsimp only [g];field_simp [m0.ne'];ring
    · have eq:=R4Rounding.splitCost A sym a f 1 g
      simp only [one_mul,one_pow,mul_one] at eq
      change energy A (fun i=>a i+g*f i)=energy A a+g^2*energy A f+g*form A a f at eq
      simpa only [aind,zero_add] using eq
  have first:=any h half quota
  have second:=any k (fun i=>⟨sub_nonneg.mpr (half i).2,sub_le_self _ (half i).1⟩) (by dsimp only [k];rw [sum_sub_distrib,rm,quota];ring)
  have pay := mul_le_mul_of_nonneg_left bill (sq_nonneg g)
  have cap := (beta_le (A:=A) hw first.1).trans_eq first.2
  have other := (beta_le (A:=A) hw second.1).trans_eq second.2
  change beta A w≤g^2*energy A (fun i=>r i-h i)+g*form A a k at other
  rw [residual_complement_cost A sym] at other
  exact ⟨first.1,second.1,le_min (by linarith only [cap,pay]) (by nlinarith only [other,pay])⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.restoration_parameters
#print axioms SparseHalfSuite.Cuts.homothetic_residual
