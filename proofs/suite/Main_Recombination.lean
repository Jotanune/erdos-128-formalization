import Main_MinCut
open Finset R3Spectral
namespace SparseHalfSuite.Recombination
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem residual_half {A : M I} (sy : symm A) (c : V I) (c0 : ∀ i,0≤c i)
    {r T : ℝ} (mass : ∑ i,c i=r) (upper : 0<r → beta A (fun i=>c i/r)≤T) :
    ∃ g : V I,(∀ i,0≤g i ∧ g i≤c i) ∧ (∑ i,g i)=r/2 ∧ energy A g≤r^2*T := by
  have rn : 0≤r := mass ▸ sum_nonneg (s:=univ) (fun i _=>c0 i)
  rcases rn.eq_or_lt with h|pos
  · refine ⟨fun _=>0,fun i=>⟨le_rfl,c0 i⟩,by simp [←h],by simp [←h,energy,R4Rounding.cost,form]⟩
  let p (i : I) := c i/r
  have cap : capacities p := ⟨fun i=>div_nonneg (c0 i) pos.le,by simp [p,div_eq_mul_inv,←sum_mul,mass,pos.ne']⟩
  obtain ⟨f,hf,ef,_⟩ := optimum A cap
  refine ⟨fun i=>r*f i,fun i=>⟨mul_nonneg pos.le (hf.1 i).1,?_⟩,?_,?_⟩
  · have h := (le_div_iff₀ pos).mp ((hf.1 i).2 : f i≤c i/r)
    simpa [mul_comm] using h
  · rw [←mul_sum,hf.2];ring
  · have eq : energy A (fun i=>r*f i)=r^2*energy A f := by simpa using R4Rounding.splitCost A sy f f r 0
    rw [eq,ef]
    exact mul_le_mul_of_nonneg_left (upper pos) (sq_nonneg _)

theorem shore_bound {A : M I} (sy : symm A) (nn : ∀ i j,0≤A i j) {w : V I} (hw : capacities w)
    (B S : Finset I) (sub : B⊆S) (s b T : ℝ) (spos : 0<s) (heavy : s/2≤b)
    (sm : ∑ i∈S,w i=s) (bm : ∑ i∈B,w i=b)
    (upper : s<1 → beta A (fun i=>shore w Sᶜ i/(1-s))≤T) :
    let k := s/(2*b)
    beta A w≤(1-s)^2*T+k^2*energy A (shore w B)+k*form A (shore w B) (shore w Sᶜ) := by
  let k := s/(2*b)
  have bp : 0<b := by linarith
  have k0 : 0≤k := div_nonneg spos.le (by positivity)
  have k1 : k≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have km : k*b=s/2 := by dsimp [k];field_simp;ring
  have n t i : 0≤shore w t i := by unfold shore;split <;> first | exact hw.1 _ | rfl
  have mb : (∑ i,shore w B i)=b := by simpa [shore,sum_ite_mem] using bm
  have full : (∑ i∈Sᶜ,w i)=1-s := by linarith [sum_add_sum_compl S w,hw.2,sm]
  have sumShore (t : Finset I) : (∑ i,shore w t i)=∑ i∈t,w i := by simp [shore,sum_ite_mem]
  have mr : (∑ i,shore w Sᶜ i)=1-s := (sumShore _).trans full
  obtain ⟨g,bounds,massG,pay⟩ := residual_half sy _ (n Sᶜ) mr (fun h=>upper (by linarith))
  let f (i : I) := k*shore w B i+1*g i
  have feasible : f∈halves w := by
    refine ⟨fun i=>⟨by dsimp [f];linarith [mul_nonneg k0 (n B i),(bounds i).1],?_⟩,?_⟩
    · have cover : shore w B i+shore w Sᶜ i≤w i := by
        by_cases ib : i∈B
        · simp [shore,ib,sub ib]
        · by_cases is : i∈S <;> simp [shore,ib,is,hw.1 i]
      dsimp [f];linarith only [mul_le_of_le_one_left (n B i) k1,(bounds i).2,cover]
    · simp [f,sum_add_distrib,←mul_sum,mb,km,massG];ring
  have cross : form A (shore w B) g≤form A (shore w B) (shore w Sᶜ) :=
    sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (row_mono nn (fun j=>(bounds j).2) i) (n B i))
  have bill := beta_le (A:=A) hw feasible
  have eq := R4Rounding.splitCost A sy (shore w B) g k 1
  change energy A f=_ at eq
  rw [eq] at bill
  simp only [one_pow,one_mul,mul_one] at bill
  change beta A w≤(1-s)^2*T+k^2*energy A (shore w B)+k*form A (shore w B) (shore w Sᶜ)
  linarith only [bill,pay,mul_le_mul_of_nonneg_left cross k0]

theorem two_regimes {s k e c β : ℝ} (s1 : s≤1) (k0 : 0≤k) (k1 : k≤1) (e0 : 0≤e)
    (c0 : 0≤c) (bill : β≤(1-s)^2*(49/2000)+k^2*e+k*c) :
    (1/5≤s → e+c≤27/6250 → β≤1/50) ∧ (1/10≤s → e+c≤1/250 → β≤4769/200000 ∧ β<3/125) := by
  have kk : k^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr k1) (show 0≤1+k by linarith)]
  have cut := mul_le_of_le_one_left c0 k1
  have edge := mul_le_of_le_one_left e0 kk
  constructor
  · intro l receipt
    have q := mul_nonneg (show 0≤s-1/5 by linarith) (show 0≤(1-s)+4/5 by linarith)
    nlinarith
  · intro l receipt
    have q := mul_nonneg (show 0≤s-1/10 by linarith) (show 0≤(1-s)+9/10 by linarith)
    constructor <;> nlinarith
end
end SparseHalfSuite.Recombination
#print axioms SparseHalfSuite.Recombination.residual_half
#print axioms SparseHalfSuite.Recombination.shore_bound
#print axioms SparseHalfSuite.Recombination.two_regimes
