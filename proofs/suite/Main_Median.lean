import Main_SphericalHalf
open Finset R3Spectral
namespace SparseHalfSuite.FormalMedian
noncomputable section
variable {I : Type} [Fintype I]

def price (D w f : V I) := ∑ i,D i*(f i-w i/2)
def radius (D w : V I) (m : ℝ) := (∑ i,w i*|D i-m|)/2

def MedianAt (D w : V I) (m : ℝ) : Prop :=
  (∑ i,if D i<m then w i else 0)≤1/2 ∧ (∑ i,if m<D i then w i else 0)≤1/2

theorem shift_price {D w f : V I} (hw : capacities w) (hf : f∈halves w) (m : ℝ) :
    price D w f=∑ i,(D i-m)*(f i-w i/2) := by
  have bal : (∑ i,(f i-w i/2))=0 := by
    simp [sum_sub_distrib,div_eq_mul_inv,←sum_mul,hf.2,hw.2]
  unfold price
  simp only [sub_mul,sum_sub_distrib,←mul_sum,bal,mul_zero,sub_zero]

theorem price_bound {D w f : V I} (hw : capacities w) (hf : f∈halves w) (m : ℝ) :
    |price D w f|≤radius D w m := by
  rw [shift_price hw hf m]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold radius
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply sum_le_sum;intro i _
  rw [abs_mul]
  calc
    _ ≤ |D i-m| * (w i/2) := mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [(hf.1 i).1],by linarith [(hf.1 i).2]⟩) (abs_nonneg _)
    _ = _ := by ring

theorem median_attained (D : V I) {w : V I} (hw : capacities w) (m : ℝ) (median : MedianAt D w m) :
    ∃ f∈halves w,price D w f=radius D w m := by
  let hi (i : I) := if m<D i then w i else 0
  let lo (i : I) := if D i<m then w i else 0
  let tie (i : I) := if D i=m then w i else 0
  let H := ∑ i,hi i
  let L := ∑ i,lo i
  let T := ∑ i,tie i
  have part i : hi i+lo i+tie i=w i := by
    rcases lt_trichotomy (D i) m with h|h|h
    · simp [hi,lo,tie,h,h.ne,not_lt_of_ge h.le]
    · simp [hi,lo,tie,h]
    · simp [hi,lo,tie,h,h.ne',not_lt_of_ge h.le]
  have total : H+L+T=1 := by
    change (∑ i,hi i)+(∑ i,lo i)+(∑ i,tie i)=1
    rw [←sum_add_distrib,←sum_add_distrib,Finset.sum_congr rfl (fun i _=>part i),hw.2]
  have Hcap : H≤1/2 := median.2
  have Lcap : L≤1/2 := median.1
  let k := (1/2-H)/T
  have lower : 0≤1/2-H := by linarith
  have upper : 1/2-H≤T := by linarith
  have k0 : 0≤k := div_nonneg lower (le_trans lower upper)
  have kt : k*T=1/2-H := by
    by_cases zero : T=0
    · rw [zero,mul_zero];linarith
    · exact div_mul_cancel₀ _ zero
  have k1 : k≤1 := by
    by_cases zero : T=0
    · simp [k,zero]
    · exact (div_le_one (lt_of_le_of_ne (le_trans lower upper) (Ne.symm zero))).mpr upper
  let f (i : I) := hi i+k*tie i
  have hf : f∈halves w := by
    refine ⟨fun i=>?_,?_⟩
    · rcases lt_trichotomy (D i) m with low|same|high
      · simp [f,hi,tie,low.ne,not_lt_of_ge low.le,hw.1 i]
      · simp [f,hi,tie,same,mul_nonneg k0 (hw.1 i),mul_le_of_le_one_left (hw.1 i) k1]
      · simp [f,hi,tie,high,high.ne',hw.1 i]
    · change (∑ i,(hi i+k*tie i))=1/2
      rw [sum_add_distrib,←mul_sum];change H+k*T=1/2;linarith
  refine ⟨f,hf,?_⟩
  rw [shift_price hw hf m]
  have eq i : (D i-m)*(f i-w i/2)=w i*|D i-m|/2 := by
    rcases lt_trichotomy (D i) m with low|same|high
    · simp [f,hi,tie,not_lt_of_ge low.le,low.ne,abs_of_neg (sub_neg.mpr low)];ring
    · simp [same]
    · simp [f,hi,tie,high,high.ne',abs_of_pos (sub_pos.mpr high)];ring
  rw [sum_congr rfl (fun i _=>eq i)]
  simp only [radius,div_eq_mul_inv,←sum_mul]
end
end SparseHalfSuite.FormalMedian
#print axioms SparseHalfSuite.FormalMedian.shift_price
#print axioms SparseHalfSuite.FormalMedian.price_bound
#print axioms SparseHalfSuite.FormalMedian.median_attained
