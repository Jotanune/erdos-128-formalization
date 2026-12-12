import Paths.Extremal

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)

open Finset
open scoped Classical

/- Representatives of the positive support. The map on null sites
can be arbitrary. The quotient uses the induced kernel on the set U. -/
structure Classes (K : Kernel ι) where
  U : Finset ι
  label : ι → ι
  pos : ∀ i∈U,0<K.w i
  mem : ∀ i,0<K.w i → label i∈U
  fixed : ∀ i∈U,label i=i
  agree : ∀ i j,0<K.w i → 0<K.w j → K.W i j=K.W (label i) (label j)
  two : ∀ i∈U,∀ j∈U,K.W i j=0 ∨ K.W i j=1

namespace Classes
variable {K} (c : Classes K)

def size (i : ι) := K.av (fun j=>if c.label j=i then 1 else 0)

def adjacent (i : ι) := c.U.filter (fun j=>K.W i j=1)

def common (i j : ι) := c.U.filter (fun k=>K.W i k=1 ∧ K.W j k=1)

theorem no_loop (K : Kernel ι) (i : ι) : K.W i i=0 := by
  by_contra he
  exact mul_ne_zero he (mul_ne_zero he he) (K.tf i i i)

theorem lump (f : ι → ℝ) : K.av (fun j=>f (c.label j)) =
    ∑ i∈c.U,c.size i*f i := by
  calc
    _ = K.av (fun j=>∑ i∈c.U,(if c.label j=i then 1 else 0)*f i) := by
      apply K.supported_eq
      intro j hj
      simp [ite_mul,c.mem j hj]
    _ = _ := by
      unfold size Kernel.av
      simp only [mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]

theorem total : ∑ i∈c.U,c.size i = 1 := by
  simpa only [mul_one,K.av_const] using (c.lump (fun _=>1)).symm

theorem nonempty : c.U.Nonempty := by
  by_contra he
  have hh:=c.total
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hh
  norm_num at hh

theorem W_label {i j : ι} (hi : 0<K.w i) (hj : 0<K.w j) :
    K.W i j=K.W i (c.label j) := by
  have he:=c.mem j hj
  rw [c.agree i j hi hj,c.agree i _ hi (c.pos _ he),c.fixed _ he]

theorem masses {s : ℝ} (hm : ∀ i ∈ c.U,c.size i=s) : (c.U.card:ℝ)*s=1 := by
  rw [←c.total,sum_congr rfl hm]
  simp

theorem degree {s : ℝ} (hm : ∀ i ∈ c.U,c.size i=s) {i : ι} (hi : i∈c.U) :
    K.d i=(c.adjacent i).card*s := by
  have hx : K.d i=K.av (fun j=>K.W i (c.label j)) := K.supported_eq
    (fun j hj=>c.W_label (c.pos i hi) hj)
  rw [hx,c.lump]
  calc
    _ = ∑ j∈c.U,if K.W i j=1 then s else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [hm j hj]
      rcases c.two i hi j hj with h|h <;> simp [h]
    _ = _ := by rw [←sum_filter]; simp [adjacent]

theorem common_count {s : ℝ} (hm : ∀ i ∈ c.U,c.size i=s) {i j : ι} (hi : i∈c.U)
    (hj : j∈c.U) : K.p i j=(c.common i j).card*s := by
  have hx : K.p i j=K.av (fun k=>K.W i (c.label k)*K.W j (c.label k)) :=
    K.supported_eq (fun k hk=>congrArg₂ (·*·) (c.W_label (c.pos _ hi) hk)
      (c.W_label (c.pos _ hj) hk))
  rw [hx,c.lump (fun k=>K.W i k*K.W j k)]
  calc
    _ = ∑ k∈c.U,if K.W i k=1 ∧ K.W j k=1 then s else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [hm k hk]
      rcases c.two i hi k hk with h|h <;> rcases c.two j hj k hk with e|e <;> simp [h,e]
    _ = _ := by rw [←sum_filter];simp [common]

theorem adj_common {i j : ι} (h : K.W i j=1) : c.common i j=∅ := by
  apply eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨_,h₁,h₂⟩:=mem_filter.mp hk
  have hh:=K.tf i j k
  rw [h,h₁,h₂] at hh
  norm_num at hh

def Uniform (n k μ : ℕ) : Prop :=
  c.U.card=n ∧ (∀ i∈c.U,c.size i=1/n) ∧ (∀ i∈c.U,(c.adjacent i).card=k) ∧
  ∀ i∈c.U,∀ j∈c.U,i≠j → K.W i j=0 → (c.common i j).card=μ

end Classes
def BlowUp (n k μ : ℕ) : Prop := ∃ c : Classes K, c.Uniform n k μ

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.Classes.total
#print axioms L128.Paths.Plan.Classes.degree
#print axioms L128.Paths.Plan.Classes.common_count
#print axioms L128.Paths.Plan.Classes.adj_common
