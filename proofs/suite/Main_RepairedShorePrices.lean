import Main_RepairedShoreLevels
import Main_WindowControlsBridge
open Finset R3Spectral
namespace SparseHalfSuite.RepairedPhysical
open SparseHalfSuite.CriticalControls
noncomputable section

def occupied (S : Finset Site) (i : Site) : ℚ := if i∈S then weight graph i else 0
def remaining (S : Finset Site) (i : Site) : ℚ := if i∈S then 0 else weight graph i
def shoreMass (S : Finset Site) : ℚ := ∑ i,occupied S i
def residualDegree (S : Finset Site) (i : Site) : ℚ := ∑ j : Site,adjacencyQ graph i j*remaining S j
def slope (S B : Finset Site) : ℚ := shoreMass S/(2*shoreMass B)
def baseCost (S B : Finset Site) : ℚ :=
  (49/2000)*(1-shoreMass S)^2+(slope S B)^2*bill graph (occupied B)
def crossing (S B : Finset Site) : ℚ := slope S B*rationalForm graph (occupied B) (remaining S)
def oldBill (S B : Finset Site) : ℝ := ((baseCost S B+crossing S B:ℚ):ℝ)
def spread (S : Finset Site) (m : ℝ) : ℝ := ∑ i : Site,(remaining S i:ℝ)*|(residualDegree S i:ℝ)-m|
def halfBill (S B : Finset Site) (m : ℝ) : ℝ :=
  ((baseCost S B+crossing S B/2:ℚ):ℝ)+spread S m/4
def repairedBill (S B : Finset Site) (m : ℝ) : ℝ := min (oldBill S B) (halfBill S B m)
def admissible (S B : Finset Site) : Prop := S.Nonempty ∧ 0<shoreMass B ∧ shoreMass S≤2*shoreMass B
instance (S B : Finset Site) : Decidable (admissible S B) := by unfold admissible;infer_instance

def medianQ : Fin 17→ℚ := ![159/574,159/574,78/287,129/574,64/287,9/41,7/41,46/287,65/574,32/287,31/574,31/574,31/574,0,0,0,0]
def tieSlope : Fin 17→ℚ := ![-1/31,-17/31,-7/8,15/32,31/33,37/61,7/8,-1/16,29/33,-5/31,-15/47,-15/31,10/11,0,0,0,0]
def dualPrice (k : Fin 17) (i : Site) : ℚ :=
  let v:=residualDegree (level k) i
  remaining (level k) i * (if medianQ k<v then 1 else if v<medianQ k then -1 else tieSlope k)
def spreadQ (k : Fin 17) : ℚ := ∑ i : Site,remaining (level k) i*|residualDegree (level k) i-medianQ k|

theorem spread_at_median (k : Fin 17) : spread (level k) (medianQ k)=(spreadQ k:ℝ) := by
  simp only [spreadQ,spread,Rat.cast_sum,Rat.cast_mul,Rat.cast_abs,Rat.cast_sub]

theorem support_price {I : Type} [Fintype I] (w d z : I→ℝ) (m0 : ℝ)
    (dom : ∀ i,|z i|≤w i) (mean : ∑ i,z i=0)
    (touch : (∑ i,z i*(d i-m0))=∑ i,w i*|d i-m0|) (m : ℝ) :
    (∑ i,w i*|d i-m0|)≤∑ i,w i*|d i-m| := by
  rw [←touch]
  have shift (t : ℝ) : (∑ i,z i*(d i-t))=∑ i,z i*d i := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,mean,zero_mul,sub_zero]
  rw [shift,←shift m]
  apply sum_le_sum;intro i _
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right (dom i) (abs_nonneg _))

def MedianCertificate (k : Fin 17) : Prop :=
  (∀ i : Site,|dualPrice k i|≤remaining (level k) i) ∧ (∑ i,dualPrice k i)=0 ∧
  (∑ i : Site,dualPrice k i*(residualDegree (level k) i-medianQ k))=spreadQ k
instance (k : Fin 17) : Decidable (MedianCertificate k) := by unfold MedianCertificate;infer_instance

theorem median_minimizes (k : Fin 17) (cert : MedianCertificate k) (m : ℝ) :
    (spreadQ k:ℝ)≤spread (level k) m := by
  obtain ⟨dom,zero,touch⟩:=cert
  have b (i : Site) : |(dualPrice k i:ℝ)|≤(remaining (level k) i:ℝ) := by exact_mod_cast dom i
  have z : (∑ i : Site,(dualPrice k i:ℝ))=0 := by exact_mod_cast zero
  have t : (∑ i : Site,(dualPrice k i:ℝ)*((residualDegree (level k) i:ℝ)-(medianQ k:ℝ)))=spread (level k) (medianQ k) := by
    rw [spread_at_median];exact_mod_cast touch
  rw [←spread_at_median];exact support_price _ _ _ _ b z t m
end
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.spread_at_median
#print axioms SparseHalfSuite.RepairedPhysical.support_price
#print axioms SparseHalfSuite.RepairedPhysical.median_minimizes
