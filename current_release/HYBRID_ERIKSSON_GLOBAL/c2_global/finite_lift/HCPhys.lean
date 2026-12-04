import HalfEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset R3Spectral
namespace HybridHC
open SparseHalfSuite
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem youngImbalance (m ell : ℝ) (h : 0 < ell) :
    m ≤ ell / 2 + m^2 / (2*ell) := by
  have v : m ≤ (ell^2+m^2)/(2*ell) :=
    (le_div_iff₀ (by linarith : 0 < 2*ell)).2 (by nlinarith only [sq_nonneg (m-ell)])
  convert v using 1
  field_simp
  ring

theorem ordered (A : M ι) (sy : symm A) (w s t : V ι) (hw : capacities w)
    (wst : w = fun i => s i+t i) (hs : ∀ i, 0≤s i) (ht : ∀ i, 0≤t i)
    (m ell b cap : ℝ) (m0 : 0≤m) (ep : 0<ell)
    (sm : ∑ i,s i=(1+m)/2) (tm : ∑ i,t i=(1-m)/2)
    (bad : b≤beta A w) (density : energy A w≤cap/2) (risk : 0≤cap/2-4*b) :
    0 ≤ energy A s + energy A t + ((cap/2-4*b)*ell/2-2*b)
      + ((cap/2-4*b)/(2*ell)-2*b)*m^2 := by
  obtain ⟨f,hm,hf,price⟩ := R4Rounding.physicalCut A sy s t m hs ht m0 sm tm
  have fhalf : f ∈ halves w := ⟨fun i => by simpa [wst] using hf i, hm⟩
  have bf := le_trans bad (beta_le hw fhalf)
  change 2*energy A f*(1+m)^2 ≤ energy A s+energy A t+m*energy A (fun i=>s i+t i) at price
  rw [←wst] at price
  have weighted := mul_nonneg (sub_nonneg.mpr bf) (sq_nonneg (1+m))
  have capgain := mul_nonneg m0 (sub_nonneg.mpr density)
  have lower : 2*b*(1+m^2) ≤ energy A s+energy A t+(cap/2-4*b)*m := by
    nlinarith only [weighted,capgain,price]
  have major := mul_nonneg risk (sub_nonneg.mpr (youngImbalance m ell ep))
  calc
    0 ≤ energy A s+energy A t+(cap/2-4*b)*(ell/2+m^2/(2*ell))-2*b*(1+m^2) := by
      nlinarith only [lower,major]
    _ = _ := by ring

/-- Both sides of the physical cut may be arbitrary. The description includes fractional splits. -/
theorem arbitrary (A : M ι) (sy : symm A) (w s t : V ι) (hw : capacities w)
    (wst : w = fun i => s i+t i) (hs : ∀ i, 0≤s i) (ht : ∀ i, 0≤t i)
    (ell b cap : ℝ) (ep : 0<ell) (bad : b≤beta A w)
    (density : energy A w≤cap/2) (risk : 0≤cap/2-4*b) :
    0 ≤ energy A s + energy A t + ((cap/2-4*b)*ell/2-2*b)
      + ((cap/2-4*b)/(2*ell)-2*b)*((∑ i,s i)-(∑ i,t i))^2 := by
  have tot : (∑ i,s i)+(∑ i,t i)=1 := by rw [←sum_add_distrib,←wst,hw.2]
  rcases le_total (∑ i,t i) (∑ i,s i) with h | h
  · exact ordered A sy w s t hw wst hs ht _ ell b cap (sub_nonneg.mpr h) ep
      (by linarith) (by linarith) bad density risk
  · have wts : w = fun i => t i+s i := by simpa only [add_comm] using wst
    have q := ordered A sy w t s hw wts ht hs ((∑ i,t i)-(∑ i,s i)) ell b cap
      (sub_nonneg.mpr h) ep (by linarith) (by linarith) bad density risk
    nlinarith only [q]

theorem signedEnergy (A : M ι) (sy : symm A) (s t : V ι) :
    (form A (fun i=>s i+t i) (fun i=>s i+t i)+
     form A (fun i=>s i-t i) (fun i=>s i-t i))/4 = energy A s+energy A t := by
  have plus := R4Rounding.splitCost A sy s t 1 1
  have minus := R4Rounding.splitCost A sy s t 1 (-1)
  simp only [one_mul,one_pow] at plus minus
  simp only [neg_one_mul,←sub_eq_add_neg] at minus
  unfold R4Rounding.cost at plus minus
  change _ = form A s s/2 + form A t t/2
  linarith only [plus,minus]

def positivePart (pick : ι → Bool) (w : V ι) (i : ι) : ℝ := if pick i then w i else 0
def negativePart (pick : ι → Bool) (w : V ι) (i : ι) : ℝ := if pick i then 0 else w i
def signedPart (pick : ι → Bool) (w : V ι) (i : ι) : ℝ :=
  positivePart pick w i - negativePart pick w i

/-- The probability convention uses directed edges and independent free samples. -/
theorem signedCut (A : M ι) (sy : symm A) (w : V ι) (hw : capacities w) (pick : ι → Bool)
    (ell b cap : ℝ) (ep : 0<ell) (bad : b≤beta A w)
    (density : energy A w≤cap/2) (risk : 0≤cap/2-4*b) :
    0 ≤ (form A w w+form A (signedPart pick w) (signedPart pick w))/4
       + ((cap/2-4*b)*ell/2-2*b)+((cap/2-4*b)/(2*ell)-2*b)*(∑ i,signedPart pick w i)^2 := by
  let s := positivePart pick w
  let t := negativePart pick w
  have wst : w = fun i => s i+t i := by
    funext i
    dsimp [s,t,positivePart,negativePart]
    split <;> simp_all
  have hs : ∀ i, 0≤s i := by intro i; unfold s positivePart; split <;> simp [hw.1]
  have ht : ∀ i, 0≤t i := by intro i; unfold t negativePart; split <;> simp [hw.1]
  have eid := signedEnergy A sy s t
  rw [←wst] at eid
  change 0 ≤ (form A w w+form A (fun i=>s i-t i) (fun i=>s i-t i))/4
    + _ + _ * (∑ i,(s i-t i))^2
  rw [eid,sum_sub_distrib]
  exact arbitrary A sy w s t hw wst hs ht ell b cap ep bad density risk

/-- A root-dependent cut in an iid sample of six labelled sites, followed by two free sites. -/
theorem markedEight (A : M ι) (sy : symm A) (w : V ι) (hw : capacities w)
    (mark : (Fin 6 → ι) → Bool) (pick : (Fin 6 → ι) → ι → Bool)
    (ell b cap : ℝ) (ep : 0<ell) (bad : b≤beta A w)
    (density : energy A w≤cap/2) (risk : 0≤cap/2-4*b) :
    0 ≤ ∑ r : Fin 6 → ι, (∏ j, w (r j)) *
       (if mark r then (form A w w+form A (signedPart (pick r) w) (signedPart (pick r) w))/4
       + ((cap/2-4*b)*ell/2-2*b)
       + ((cap/2-4*b)/(2*ell)-2*b)*(∑ i,∑ j,signedPart (pick r) w i*signedPart (pick r) w j)
       else 0) := by
  apply sum_nonneg
  intro r _
  apply mul_nonneg (prod_nonneg (fun j _ => hw.1 (r j)))
  split
  · simp only [←Finset.mul_sum,←Finset.sum_mul,←sq]
    exact signedCut A sy w hw (pick r) ell b cap ep bad density risk
  · exact le_rfl

end
end HybridHC
#print axioms HybridHC.markedEight

