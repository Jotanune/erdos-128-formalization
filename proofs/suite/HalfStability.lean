import HalfEnergy
open Finset R3Spectral
namespace SparseHalfSuite
noncomputable section
variable {ι : Type} [Fintype ι]

theorem form_bound {A : M ι} (hA : ∀ i j, A i j ≤ 1) {u v : V ι}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    form A u v ≤ (∑ i, u i) * ∑ j, v j := by
  unfold form
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row_upper hA hv i) (hu i)

theorem refill_cost {A : M ι} (hs : symm A) (ha : ∀ i j, A i j ≤ 1) {l g : V ι}
    (hl : ∀ i, 0 ≤ l i) (hle : ∀ i, l i ≤ g i) (hg : ∑ i, g i = 1/2) :
    energy A g - energy A l ≤ (1/2 - ∑ i, l i)/2 := by
  classical
  let d : V ι := fun i => g i - l i
  have hd : ∀ i, 0 ≤ d i := fun i => sub_nonneg.mpr (hle i)
  have ds : ∑ i, d i = 1/2 - ∑ i, l i := by simp [d,Finset.sum_sub_distrib,hg]
  have ls : ∑ i, l i ≤ 1/2 := hg ▸ sum_le_sum (fun i _ => hle i)
  have bg := form_bound ha hd (fun i => (hl i).trans (hle i))
  have bl := form_bound ha hd hl
  rw [hg] at bg
  have bl' := bl.trans (mul_le_mul_of_nonneg_left ls (sum_nonneg fun i _ => hd i))
  have red (v : V ι) : form A d v = form A g v - form A l v := by
    simpa [d,sub_eq_add_neg] using form_add_left A g l v 1 (-1)
  rw [red,form_symm hs l g] at bg
  rw [red] at bl'
  unfold energy R4Rounding.cost
  linarith only [bg,bl',ds]

theorem transfer_half {A : M ι} (hs : symm A) (h0 : ∀ i j, 0 ≤ A i j)
    (h1 : ∀ i j, A i j ≤ 1) {w v f : V ι} (hw : capacities w) (hv : capacities v)
    (hf : f ∈ halves w) : ∃ g ∈ halves v,
      energy A g ≤ energy A f + (∑ i, |w i - v i|)/4 := by
  classical
  let l := fun i => min (f i) (v i)
  let m := ∑ i, l i
  have l0 : ∀ i, 0 ≤ l i := fun i => le_min (hf.1 i).1 (hv.1 i)
  have lf : ∀ i, l i ≤ f i := fun i => min_le_left _ _
  have lv : ∀ i, l i ≤ v i := fun i => min_le_right _ _
  have mh : m ≤ 1/2 := (sum_le_sum fun i _ => lf i).trans_eq hf.2
  have den : 0 < 1-m := by linarith
  let k := (1/2-m)/(1-m)
  have k0 : 0 ≤ k := div_nonneg (by linarith) den.le
  have k1 : k ≤ 1 := (div_le_one den).mpr (by linarith)
  have ke : k*(1-m) = 1/2-m := div_mul_cancel₀ _ den.ne'
  let g := fun i => l i + k*(v i-l i)
  have lg i : l i ≤ g i := le_add_of_nonneg_right (mul_nonneg k0 (sub_nonneg.mpr (lv i)))
  have cap i : g i ≤ v i := by
    have := mul_le_of_le_one_left (sub_nonneg.mpr (lv i)) k1
    dsimp [g]; linarith
  have gs : ∑ i, g i = 1/2 := by
    simp only [g,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hv.2]
    change m+k*(1-m)=1/2
    linarith
  have lost i : 2*(f i-l i) ≤ (w i-v i)+|w i-v i| := by
    by_cases h : f i ≤ v i
    · simp [l,min_eq_left h]; linarith [neg_abs_le (w i-v i)]
    · simp [l,min_eq_right (le_of_not_ge h)]
      linarith [(hf.1 i).2, le_abs_self (w i-v i)]
  have sumlost := sum_le_sum (s:=Finset.univ) (fun i _ => lost i)
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,hw.2,hv.2,hf.2] at sumlost
  refine ⟨g,⟨fun i => ⟨(l0 i).trans (lg i),cap i⟩,gs⟩,?_⟩
  linarith only [sumlost,refill_cost hs h1 l0 lg gs,energy_mono h0 l0 lf]

theorem beta_lipschitz {A : M ι} (hs : symm A) (h0 : ∀ i j, 0 ≤ A i j)
    (h1 : ∀ i j, A i j ≤ 1) {w v : V ι} (hw : capacities w) (hv : capacities v) :
    |beta A w-beta A v| ≤ (∑ i, |w i-v i|)/4 := by
  have one {p q : V ι} (hp : capacities p) (hq : capacities q) :
      beta A q ≤ beta A p + (∑ i, |p i-q i|)/4 := by
    obtain ⟨f,hf,ef,_⟩ := optimum A hp
    obtain ⟨g,hg,h⟩ := transfer_half hs h0 h1 hp hq hf
    exact (beta_le hq hg).trans (ef ▸ h)
  have rev := one hv hw
  simp_rw [abs_sub_comm (v _) (w _)] at rev
  exact abs_le.mpr ⟨by linarith [one hw hv],by linarith⟩
end
end SparseHalfSuite
#print axioms SparseHalfSuite.form_bound
#print axioms SparseHalfSuite.refill_cost
#print axioms SparseHalfSuite.transfer_half
#print axioms SparseHalfSuite.beta_lipschitz
