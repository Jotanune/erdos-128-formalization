import Paths.Space

namespace L128.Paths.Kernel
open Finset
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


def edge (f : ι → ι → ι → ℝ) :=
  K.tr fun i j k => (1-K.W i j)*(1-K.W i k)*K.W j k*f i j k
def star (f : ι → ι → ι → ℝ) :=
  K.tr fun i j k => (1-K.W i j)*(1-K.W i k)*f i j k
def empty (f : ι → ι → ι → ℝ) :=
  K.tr fun i j k => (1-K.W i j)*(1-K.W i k)*(1-K.W j k)*f i j k
def gap (f : ι → ι → ℝ) :=
  K.pair fun i j => (1-K.W i j)*f i j

theorem flip_edge (f : ι → ι → ι → ℝ) : K.edge f=K.edge (fun i j k=>f i k j) := by
  unfold edge
  rw [K.swap_right]
  apply K.eq_tr
  intro i j k
  rw [K.sym k j]
  ring

theorem swap_empty (f : ι → ι → ι → ℝ) : K.empty f=K.empty (fun j i k=>f i j k) := by
  unfold empty
  rw [K.swap_left]
  apply K.eq_tr
  intro i j k
  rw [K.sym j i]
  ring

theorem flip_empty (f : ι → ι → ι → ℝ) : K.empty f=K.empty (fun i j k=>f i k j) := by
  unfold empty
  rw [K.swap_right]
  apply K.eq_tr
  intro i j k
  rw [K.sym k j]
  ring

theorem cycle_empty (f : ι → ι → ι → ℝ) : K.empty f=K.empty (fun j k i=>f i j k) :=
  (K.swap_empty f).trans (K.flip_empty (fun j i k=>f i j k))

theorem edge_nonneg {f : ι → ι → ι → ℝ} (h : ∀ i j k,0 ≤ f i j k) : 0 ≤ K.edge f :=
  K.av_nonneg fun i=>K.av_nonneg fun j=>K.av_nonneg fun k=>
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (K.bounds i j).2)
      (sub_nonneg.mpr (K.bounds i k).2)) (K.bounds j k).1) (h i j k)
    
theorem identity (f : ι → ι → ι → ℝ) : K.empty f = K.star f - K.edge f := by
  unfold empty star edge tr
  simp only [← K.av_sub]
  apply K.eq_av
  intro i
  apply K.eq_av
  intro j
  apply K.eq_av
  intro k
  ring

theorem pair_add (f h : ι → ι → ℝ) :
    K.pair (fun i j=>f i j+h i j) = K.pair f + K.pair h := by
  simp only [pair,mul_add,K.av_add]
theorem pair_sub (f h : ι → ι → ℝ) :
    K.pair (fun i j=>f i j-h i j) = K.pair f - K.pair h := by
  simp only [pair,mul_sub,K.av_sub]
theorem pair_mul (c : ℝ) (f : ι → ι → ℝ) :
    K.pair (fun i j=>c*f i j) = c*K.pair f := by
  simp only [pair,K.av_mul]


theorem tr_add (f h : ι → ι → ι → ℝ) :
    K.tr (fun i j k=>f i j k+h i j k) = K.tr f + K.tr h := by
  simp only [tr,mul_add,K.av_add]
theorem tr_sub (f h : ι → ι → ι → ℝ) :
    K.tr (fun i j k=>f i j k-h i j k) = K.tr f - K.tr h := by
  simp only [tr,mul_sub,K.av_sub]
theorem tr_mul (c : ℝ) (f : ι → ι → ι → ℝ) :
    K.tr (fun i j k=>c*f i j k) = c*K.tr f := by
  simp only [tr,K.av_mul]


theorem empty_add (f h : ι → ι → ι → ℝ) :
    K.empty (fun i j k=>f i j k+h i j k) = K.empty f + K.empty h := by
  simp only [empty,tr,mul_add,K.av_add]
theorem empty_sub (f h : ι → ι → ι → ℝ) :
    K.empty (fun i j k=>f i j k-h i j k) = K.empty f - K.empty h := by
  simp only [empty,tr,mul_sub,K.av_sub]
theorem empty_mul (c : ℝ) (f : ι → ι → ι → ℝ) :
    K.empty (fun i j k=>c*f i j k) = c*K.empty f := by
  unfold empty
  rw [← K.tr_mul]
  apply K.eq_tr
  intro i j k
  ring


theorem gap_add (f h : ι → ι → ℝ) :
    K.gap (fun i j=>f i j+h i j) = K.gap f + K.gap h := by
  simp only [gap,pair,mul_add,K.av_add]
theorem gap_sub (f h : ι → ι → ℝ) :
    K.gap (fun i j=>f i j-h i j) = K.gap f - K.gap h := by
  simp only [gap,pair,mul_sub,K.av_sub]
theorem gap_mul (c : ℝ) (f : ι → ι → ℝ) :
    K.gap (fun i j=>c*f i j) = c*K.gap f := by
  unfold gap
  rw [← K.pair_mul]
  apply K.eq_pair
  intro i j
  ring


theorem edge_add (f h : ι → ι → ι → ℝ) :
    K.edge (fun i j k=>f i j k+h i j k) = K.edge f + K.edge h := by
  simp only [edge,tr,mul_add,K.av_add]
theorem edge_sub (f h : ι → ι → ι → ℝ) :
    K.edge (fun i j k=>f i j k-h i j k) = K.edge f - K.edge h := by
  simp only [edge,tr,mul_sub,K.av_sub]
theorem edge_mul (c : ℝ) (f : ι → ι → ι → ℝ) :
    K.edge (fun i j k=>c*f i j k) = c*K.edge f := by
  unfold edge
  rw [← K.tr_mul]
  apply K.eq_tr
  intro i j k
  ring

end
end L128.Paths.Kernel
#print axioms L128.Paths.Kernel.identity
#print axioms L128.Paths.Kernel.cycle_empty
#print axioms L128.Paths.Kernel.edge_nonneg
