import Main_Core
import R4_SphereContinuity
open Finset R3Spectral
namespace SparseHalfSuite.SphericalHalf
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def completion (g : V I) : M I := fun i j=>g i*g j+if i=j then 1-(g i)^2 else 0

theorem private_corr {g : V I} (box : ∀ i,-1≤g i ∧ g i≤1) : completion g∈corr := by
  refine ⟨fun i j=>by by_cases e : i=j <;> simp [completion,e,Ne.symm,mul_comm],fun i=>by simp [completion];ring,?_⟩
  intro u
  have eq : form (completion g) u u=(∑ i,u i*g i)^2+∑ i,(1-(g i)^2)*(u i)^2 := by
    unfold form row completion
    simp only [add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      mul_add]
    congr 1
    · simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _;ring
    · apply sum_congr rfl;intro i _;ring
  rw [eq]
  apply add_nonneg (sq_nonneg _)
  apply sum_nonneg;intro i _
  apply mul_nonneg _ (sq_nonneg _)
  nlinarith only [mul_nonneg (show 0≤1+g i by linarith [(box i).1]) (sub_nonneg.mpr (box i).2)]

omit [DecidableEq I] in
theorem signed_coordinates {w f : V I} (hw : capacities w) (hf : f∈halves w) :
    ∃ g : V I,(∀ i,-1≤g i ∧ g i≤1) ∧ ∀ i,w i*g i=2*f i-w i := by
  let g (i : I) := (2*f i-w i)/w i
  have zero i (h : w i=0) : f i=0 := by linarith [(hf.1 i).1,(hf.1 i).2]
  refine ⟨g,fun i=>?_,fun i=>?_⟩
  · rcases (hw.1 i).eq_or_lt with h|h
    · simp [g,←h]
    · refine ⟨(le_div_iff₀ h).mpr (by linarith [(hf.1 i).1]),
        (div_le_iff₀ h).mpr (by linarith [(hf.1 i).2])⟩
  · by_cases z : w i=0
    · simp [g,z,zero i z]
    · dsimp [g];field_simp

theorem gram_bill {A : M I} (diag : ∀ i,A i i=0) (w g z : V I) (scaled : ∀ i,w i*g i=z i) :
    gramCost A w (completion g)=(form A w w+form A z z)/2 := by
  unfold gramCost
  congr 2
  unfold dotCost form row
  simp only [Finset.mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  by_cases same : i=j
  · subst j;simp [diag]
  · simp only [completion,if_neg same,add_zero,←scaled]
    ring

theorem floor {A : M I} (sym : symm A) (diag : ∀ i,A i i=0) (nn : ∀ i j,0≤A i j)
    {w : V I} (hw : capacities w) (median : ℝ) :
    max 0 (R4Sphere.sphereValue A w/4-(∑ i,w i*|row A w i-median|)/4)≤beta A w := by
  obtain ⟨f,hf,ef,_⟩ := optimum A hw
  obtain ⟨g,box,scaled⟩ := signed_coordinates hw hf
  let z (i : I) := 2*f i+(-1)*w i
  have scaled' i : w i*g i=z i := by dsimp [z];linarith only [scaled i]
  obtain ⟨X,Xc,Xmin⟩ := minimum_exists A w
  have gram : gramCost A w X≤gramCost A w (completion g) := Xmin (private_corr box)
  rw [←R4Sphere.valueAtMin A w Xc Xmin,gram_bill diag w g z scaled'] at gram
  have expand : form A z z=4*form A f f-4*form A f w+form A w w := by
    unfold z
    rw [form_add_left,form_add_right,form_add_right,form_symm sym w f];ring
  rw [expand] at gram
  have shift : (∑ i,(row A w i-median)*(w i/2-f i))=form A w w/2-form A f w := by
    have e i : (row A w i-median)*(w i/2-f i)=
        (1/2)*(w i*row A w i)-f i*row A w i-median*(w i/2-f i) := by ring
    simp only [e,sum_sub_distrib,←mul_sum,form]
    simp only [div_eq_mul_inv,←sum_mul,hw.2,hf.2];ring
  have cap i : (row A w i-median)*(w i/2-f i)≤(1/2)*(w i*|row A w i-median|) := by
    calc
      _ ≤ |row A w i-median| * |w i/2-f i| := by rw [←abs_mul];exact le_abs_self _
      _ ≤ |row A w i-median| * (w i/2) := mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [(hf.1 i).2],by linarith [(hf.1 i).1]⟩) (abs_nonneg _)
      _ = _ := by ring
  have imbalance := sum_le_sum (s:=univ) (fun i _=>cap i)
  rw [shift,←mul_sum] at imbalance
  rw [←ef];unfold energy R4Rounding.cost
  apply max_le
  · unfold form row
    exact div_nonneg (sum_nonneg (fun i _=>mul_nonneg (hf.1 i).1 (sum_nonneg
      (fun j _=>mul_nonneg (nn i j) (hf.1 j).1)))) (by norm_num)
  · linarith

end
end SparseHalfSuite.SphericalHalf
#print axioms SparseHalfSuite.SphericalHalf.private_corr
#print axioms SparseHalfSuite.SphericalHalf.signed_coordinates
#print axioms SparseHalfSuite.SphericalHalf.gram_bill
#print axioms SparseHalfSuite.SphericalHalf.floor
