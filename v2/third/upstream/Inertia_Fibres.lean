import HalfStability
open Finset R3Spectral
namespace SparseHalfSuite
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

def push (φ : ι → κ) (w : V ι) (j : κ) : ℝ := ∑ i, if φ i=j then w i else 0

theorem push_test (φ : ι → κ) (w : V ι) (c : V κ) :
    ∑ j,push φ w j * c j = ∑ i,w i * c (φ i) := by
  classical
  simp only [push,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem push_mass (φ : ι → κ) (w : V ι) : ∑ j,push φ w j = ∑ i,w i := by
  simpa using push_test φ w (fun _ => 1)

theorem push_capacity (φ : ι → κ) {w : V ι} (hw : capacities w) : capacities (push φ w) := by
  refine ⟨fun j => sum_nonneg fun i _ => ?_,(push_mass φ w).trans hw.2⟩
  split_ifs
  · exact hw.1 i
  · exact le_rfl

theorem push_energy (φ : ι → κ) (H : M κ) (f : V ι) :
    energy H (push φ f) = energy (fun i j => H (φ i) (φ j)) f := by
  unfold energy R4Rounding.cost form
  congr 1
  rw [push_test]
  apply sum_congr rfl
  intro i _
  congr 1
  simpa [row,mul_comm] using push_test φ f (H (φ i))

theorem lift_half (φ : ι → κ) {A : M ι} {H : M κ}
    (hom : ∀ i j,A i j ≤ H (φ i) (φ j)) {w : V ι} (hw : capacities w)
    {F : V κ} (hF : F ∈ halves (push φ w)) :
    ∃ f ∈ halves w, push φ f = F ∧ energy A f ≤ energy H F := by
  classical
  let c := fun j => F j / push φ w j
  have pm := push_capacity φ hw
  have c0 j : 0 ≤ c j := div_nonneg (hF.1 j).1 (pm.1 j)
  have c1 j : c j ≤ 1 := by
    rcases (pm.1 j).eq_or_lt with h|h
    · simp [c,← h]
    · exact (div_le_one h).mpr (hF.1 j).2
  let f := fun i => w i*c (φ i)
  have f0 i : 0 ≤ f i := mul_nonneg (hw.1 i) (c0 _)
  have packed : push φ f = F := by
    funext j
    have e : push φ f j = push φ w j * c j := by
      unfold push
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      by_cases h : φ i=j <;> simp [h,f]
    rw [e]
    rcases (pm.1 j).eq_or_lt with h|h
    · have hF0 : F j=0 := by linarith [(hF.1 j).1,(hF.1 j).2]
      simp [hF0,←h]
    · dsimp [c];field_simp
  have half : f ∈ halves w := ⟨fun i => ⟨f0 i,mul_le_of_le_one_right (hw.1 i) (c1 _)⟩,
    (push_mass φ f).symm.trans (packed ▸ hF.2)⟩
  refine ⟨f,half,packed,?_⟩
  rw [← packed,push_energy]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (f0 i)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hom i j) (f0 j)

theorem hom_bound (φ : ι → κ) {A : M ι} {H : M κ}
    (hom : ∀ i j,A i j≤H (φ i) (φ j)) {w : V ι} (hw : capacities w) :
    beta A w ≤ beta H (push φ w) := by
  obtain ⟨F,hF,ef,_⟩ := optimum H (push_capacity φ hw)
  obtain ⟨f,hf,_,h⟩ := lift_half φ hom hw hF
  exact (beta_le hw hf).trans (h.trans_eq ef)

theorem cayley_pullback (φ : ι → κ) {A : M ι} {H : M κ} (hs : symm H)
    (h0 : ∀ i j,0 ≤ H i j) (h1 : ∀ i j,H i j ≤ 1)
    (hom : ∀ i j,A i j ≤ H (φ i) (φ j)) {w : V ι} (hw : capacities w)
    {u : V κ} (hu : capacities u) (host : beta H u ≤ 15/752)
    (near : ∑ j, |push φ w j-u j| ≤ 1/4700) : beta A w ≤ 1/50 := by
  have cap := beta_lipschitz hs h0 h1 (push_capacity φ hw) hu
  linarith [le_abs_self (beta H (push φ w)-beta H u),hom_bound φ hom hw]
end
end SparseHalfSuite
#print axioms SparseHalfSuite.push_test
#print axioms SparseHalfSuite.push_mass
#print axioms SparseHalfSuite.push_capacity
#print axioms SparseHalfSuite.push_energy
#print axioms SparseHalfSuite.lift_half
#print axioms SparseHalfSuite.hom_bound
#print axioms SparseHalfSuite.cayley_pullback
