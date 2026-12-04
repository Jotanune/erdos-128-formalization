import HCPhys
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset R3Spectral
namespace HybridTwoArms
open SparseHalfSuite
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem orientedPrices (A : M ι) (sy : symm A) (w u v : V ι) (hw : capacities w)
    (wuv : w = fun i => u i+v i) (hu : ∀ i, 0≤u i) (hv : ∀ i, 0≤v i)
    (s b : ℝ) (s0 : 0≤s) (um : ∑ i,u i=(1+s)/2) (vm : ∑ i,v i=(1-s)/2)
    (bad : b≤beta A w) :
    b*(1+s)^2 ≤ energy A u ∧
    b*(1+s)^2 ≤ (1+s)*energy A v-s*energy A u+s*(1+s)*energy A w := by
  let k := (1+s)⁻¹
  have pos : 0<1+s := by linarith
  have k0 : 0≤k := inv_nonneg.mpr pos.le
  have k1 : k≤1 := inv_le_one_of_one_le₀ (by linarith)
  have kt : k*(1+s)=1 := inv_mul_cancel₀ pos.ne'
  have kt' : (1-k)*(1+s)=s := by linarith only [kt]
  have aa : k^2*(1+s)^2=1 := by rw [←mul_pow,kt,one_pow]
  have cc : (1-k)^2*(1+s)^2=s^2 := by rw [←mul_pow,kt']
  have hu' : (fun i=>k*u i) ∈ halves w := by
    refine ⟨fun i=>⟨mul_nonneg k0 (hu i),?_⟩,?_⟩
    · rw [wuv];exact (mul_le_of_le_one_left (hu i) k1).trans (le_add_of_nonneg_right (hv i))
    · rw [←mul_sum,um];linarith only [kt]
  have hv' : (fun i=>(1-k)*u i+1*v i) ∈ halves w := by
    refine ⟨fun i=>⟨add_nonneg (mul_nonneg (sub_nonneg.mpr k1) (hu i)) (by simpa using hv i),?_⟩,?_⟩
    · rw [wuv]; dsimp; simp only [one_mul];exact add_le_add_right (mul_le_of_le_one_left (hu i) (by linarith)) _
    · rw [sum_add_distrib,←mul_sum,←mul_sum,um,vm];linarith only [kt]
  have eu := R4Rounding.splitCost A sy u v k 0
  simp only [zero_mul,add_zero,zero_pow (by decide : 2≠0),mul_zero] at eu
  have ev := R4Rounding.splitCost A sy u v (1-k) 1
  simp only [one_pow,one_mul,mul_one] at ev
  have ew := R4Rounding.splitCost A sy u v 1 1
  simp only [one_mul,one_pow,mul_one] at ew
  rw [←wuv] at ew
  have bu := mul_le_mul_of_nonneg_right (le_trans bad (beta_le hw hu')) (sq_nonneg (1+s))
  have bv := mul_le_mul_of_nonneg_right (le_trans bad (beta_le hw hv')) (sq_nonneg (1+s))
  change b*(1+s)^2 ≤ R4Rounding.cost A (fun i=>k*u i)*(1+s)^2 at bu
  change b*(1+s)^2 ≤ R4Rounding.cost A (fun i=>(1-k)*u i+1*v i)*(1+s)^2 at bv
  rw [eu] at bu
  simp only [one_mul] at bv
  rw [ev] at bv
  change _ ≤ R4Rounding.cost A u ∧ _ ≤ (1+s)*R4Rounding.cost A v-s*R4Rounding.cost A u+s*(1+s)*R4Rounding.cost A w
  rw [ew]
  constructor
  · nlinarith only [bu,congrArg (fun z : ℝ=>R4Rounding.cost A u*z) aa]
  · nlinarith only [bv,congrArg (fun z : ℝ=>R4Rounding.cost A u*z) cc,
      congrArg (fun z : ℝ=>(1+s)*form A u v*z) kt']

theorem feasibleH {a k s : ℝ} (ha : |a|≤1) (hk : |a|+|1+k|≤2) (hs : |s|≤1) :
    |(a+k*s)+s|≤1+|s| := by
  have v := abs_add_le a ((1+k)*s)
  rw [abs_mul] at v
  have h1 := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hs)
  have h2 := mul_nonneg (show 0≤2-|a|-|1+k| by linarith) (abs_nonneg s)
  rw [show (a+k*s)+s=a+(1+k)*s by ring]
  nlinarith only [v,h1,h2]

theorem orientedCombination {s p l r h b : ℝ} (s0 : 0≤s)
    (he : |h+s|≤1+|s|) (first : b*(1+s)^2≤l)
    (second : b*(1+s)^2≤(1+s)*r-s*l+s*(1+s)*p) :
    0 ≤ l+r+(p-4*b)*|s|-2*b*(1+s^2)+h*(l-r-s*p) := by
  rw [abs_of_nonneg s0] at he ⊢
  obtain ⟨lo,hi⟩ := abs_le.mp he
  rcases le_total 0 (l-r-s*p) with hp | hp
  · nlinarith only [second,mul_nonneg (show 0≤h+1+2*s by linarith) hp]
  · nlinarith only [first,mul_nonneg (show 0≤1-h by linarith) (neg_nonneg.mpr hp)]

theorem arbitrary (A : M ι) (sy : symm A) (w u v : V ι) (hw : capacities w)
    (wuv : w = fun i => u i+v i) (hu : ∀ i, 0≤u i) (hv : ∀ i, 0≤v i)
    (s h b : ℝ) (um : ∑ i,u i=(1+s)/2) (vm : ∑ i,v i=(1-s)/2)
    (he : |h+s|≤1+|s|) (bad : b≤beta A w) :
    0 ≤ energy A u+energy A v + (energy A w-4*b)*|s|-2*b*(1+s^2)
      + h*(energy A u-energy A v-s*energy A w) := by
  rcases le_total 0 s with pos | neg
  · obtain ⟨p,q⟩ := orientedPrices A sy w u v hw wuv hu hv s b pos um vm bad
    exact orientedCombination pos he p q
  · have wvu : w = fun i=>v i+u i := by simpa only [add_comm] using wuv
    have ns : 0≤ -s := neg_nonneg.mpr neg
    have h' : |(-h)+(-s)| ≤ 1+|-s| := by simpa only [←neg_add,abs_neg] using he
    obtain ⟨p,q⟩ := orientedPrices A sy w v u hw wvu hv hu (-s) b ns
      (by linarith only [vm]) (by linarith only [um]) bad
    have z := orientedCombination ns h' p q
    rw [abs_neg] at z
    nlinarith only [z]


theorem priceYoung {r b C k s A : ℝ} (pos : 0<C+k*r)
    (id : 4*(C+k*r)*A=(r-4*b)^2) :
    (r-4*b)*|s| ≤ A+(C+k*r)*s^2 := by
  apply (mul_le_mul_left pos).mp
  have eq := congrArg (fun z : ℝ => (C+k*r)^2*z) (sq_abs s)
  nlinarith only [sq_nonneg (2*(C+k*r)*|s|-(r-4*b)),id,eq]

theorem affineEnvelope {L H P u v C k s b AL AH : ℝ}
    (hn : 0≤u) (hm : 0≤v) (one : u+v=1) (p : P=u*L+v*H)
    (lo : (L-4*b)*|s|≤AL+(C+k*L)*s^2)
    (hi : (H-4*b)*|s|≤AH+(C+k*H)*s^2) :
    (P-4*b)*|s|-k*P*s^2≤u*AL+v*AH+C*s^2 := by
  rw [p]
  have z := congrArg (fun z : ℝ => (C*s^2+4*b*|s|)*z) one
  nlinarith only [mul_nonneg hn (sub_nonneg.mpr lo),mul_nonneg hm (sub_nonneg.mpr hi),z]

theorem capFifth {s p I d a k b e H : ℝ} (ep : 0<e) (p0 : 4*b≤p)
    (pH : p≤H) (ck : 0≤1/(2*e)-k)
    (cut : 0≤I+(p-4*b)*|s|-2*b*(1+s^2)+(a+k*s)*(d-s*p)) :
    0≤I + a*d+k*s*d-a*s*p-2*b*(1+e)+e/2*p
       + (-2*b-2*b/e+H*(1/(2*e)-k))*s^2 := by
  have q : |s|≤e/2+s^2/(2*e) := by
    have z := sq_nonneg (|s|-e)
    rw [sub_sq,sq_abs] at z
    have q0 : |s|≤(e^2+s^2)/(2*e) := (le_div_iff₀ (by linarith)).mpr (by nlinarith only [z])
    calc
      |s| ≤ (e^2+s^2)/(2*e) := q0
      _ = _ := by field_simp; ring
  have m := mul_nonneg (sub_nonneg.mpr p0) (sub_nonneg.mpr q)
  have f := mul_nonneg (mul_nonneg (sub_nonneg.mpr pH) ck) (sq_nonneg s)
  have wit := add_nonneg (add_nonneg cut m) f
  convert wit using 1
  field_simp
  ring



theorem combinedBalance {s p I d a k b L H u v C AL AH : ℝ}
    (cut : 0≤I+(p-4*b)*|s|-2*b*(1+s^2)+(a+k*s)*(d-s*p))
    (um : 0≤u) (vm : 0≤v) (one : u+v=1) (pval : p=u*L+v*H)
    (posL : 0<C+k*L) (posH : 0<C+k*H)
    (idL : 4*(C+k*L)*AL=(L-4*b)^2) (idH : 4*(C+k*H)*AH=(H-4*b)^2) :
    0≤I+a*d+k*s*d-a*s*p+u*AL+v*AH+(C-2*b)*s^2-2*b := by
  have lp := priceYoung (s:=s) posL idL
  have hp := priceYoung (s:=s) posH idH
  have h := affineEnvelope um vm one pval lp hp
  nlinarith only [cut,h]

omit [DecidableEq ι] in
/-- A root event can be tested on a repeated iid sample. The sign partition may depend on the roots. -/
theorem marked {t : ℕ} (w : V ι) (hw : capacities w) (r : (Fin t → ι) → ℝ)
    (event : (Fin t → ι) → Prop) [DecidablePred event]
    (step : ∀ x, event x → 0≤r x) :
    0≤ ∑ x : Fin t → ι, (∏ j, w (x j)) * (if event x then r x else 0) := by
  apply sum_nonneg
  intro x _
  apply mul_nonneg (prod_nonneg (fun j _ => hw.1 (x j)))
  split <;> rename_i hh
  · exact step x hh
  · exact le_rfl


end
end HybridTwoArms
#print axioms HybridTwoArms.arbitrary
#print axioms HybridTwoArms.feasibleH
#print axioms HybridTwoArms.priceYoung
#print axioms HybridTwoArms.affineEnvelope
#print axioms HybridTwoArms.capFifth
#print axioms HybridTwoArms.combinedBalance
#print axioms HybridTwoArms.marked

