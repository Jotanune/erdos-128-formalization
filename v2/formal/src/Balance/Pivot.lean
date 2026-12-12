import Balance.Space
import Universal.Moments

/- Elementary rounding on two or three columns. Along an alternating
   cycle, each column is changed at two vertices with opposite signs.
   The energy on the cycle is therefore concave. -/
namespace L128.Balance
open Erdos128 L128.Universal L128.Universal.Fill Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {V R : Type*} [Fintype V] [Fintype R] {G : SimpleGraph V}
   {b : ℝ} {M D : R → V → ℝ} {n : ℕ}

def Frag (x : ℝ) : Prop := 0 < x ∧ x < 1

structure Plan (G : SimpleGraph V) (n : ℕ) (b : ℝ) (M : R → V → ℝ) : Prop where
  nn : ∀ a i, 0 ≤ M a i
  row : ∀ i, ∑ a,M a i = 1
  col : ∀ a, ∑ i,M a i = n
  cost : ∑ a, energy G (M a) ≤ b

def sites (M : R → V → ℝ) := univ.filter (fun x : R × V => 0 < M x.1 x.2)

theorem Plan.cap (h : Plan G n b M) (a : R) (i : V) : M a i ≤ 1 :=
  (single_le_sum (f:=fun r=>M r i) (fun r _=>h.nn r i) (mem_univ a)).trans_eq (h.row i)

theorem companion {I : Type*} [Fintype I] (x : I → ℝ) (nn : ∀ i, 0 ≤ x i)
    (hu : ∀ i,x i ≤ 1) (hm : ∑ i,x i = n) {i : I} (hi : Frag (x i)) :
    ∃ j, j ≠ i ∧ Frag (x j) := by
  by_contra! h
  have he (k : I) : x k = (if x k=1 then 1 else 0)+(if k=i then x i else 0) := by
    by_cases ki : k=i
    · subst k
      simp [hi.2.ne]
    rw [if_neg ki,add_zero]
    split_ifs with hk
    · exact hk
    · exact le_antisymm (le_of_not_gt fun h' => h k ki ⟨h',lt_of_le_of_ne (hu k) hk⟩) (nn k)
  have heq : ∑ k,x k = ∑ k,((if x k=1 then 1 else 0)+(if k=i then x i else 0)) :=
    sum_congr rfl fun k _ => he k
  let S := univ.filter (fun k => x k=1)
  have hS : ∑ k,(if x k=1 then (1:ℝ) else 0) = S.card := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [hm,sum_add_distrib,hS] at heq
  simp only [sum_ite_eq',mem_univ,if_true] at heq
  obtain ⟨hl,hr⟩ := hi
  have h₁ : S.card < n := by exact_mod_cast (show (S.card:ℝ)<n by linarith)
  have h₂ : n < S.card+1 := by exact_mod_cast (show (n:ℝ)<S.card+1 by linarith)
  omega

structure Direction (M D : R → V → ℝ) : Prop where
  down : ∃ a i, D a i = -1
  native : ∀ a i, D a i ≠ 0 → 0 < M a i
  unit : ∀ a i, D a i < 0 → D a i = -1
  row : ∀ i, ∑ a,D a i = 0
  col : ∀ a, ∑ i,D a i = 0

def step (M D : R → V → ℝ) (t : ℝ) (a : R) (i : V) := M a i+t*D a i

theorem drop (h : Plan G n b M) (d : Direction M D) (hc : ∀ a, energy G (D a) ≤ 0)
    (hg : ∑ a,interaction G (M a) (D a) ≤ 0) :
    ∃ W : R → V → ℝ, Plan G n b W ∧ (sites W).card < (sites M).card := by
  let S := univ.filter (fun p : R × V => D p.1 p.2 < 0)
  have hn : S.Nonempty := by
    obtain ⟨a,i,hi⟩ := d.down
    exact ⟨(a,i),mem_filter.mpr ⟨mem_univ _,show D a i < 0 by linarith⟩⟩
  obtain ⟨q,hq,hl⟩ := exists_min_image S (fun p => M p.1 p.2) hn
  have hq' := (mem_filter.mp hq).2
  let t := M q.1 q.2
  have hp : 0 < t := d.native _ _ (ne_of_lt hq')
  refine ⟨step M D t,⟨?_,?_,?_,?_⟩,?_⟩
  · intro a i
    unfold step
    rcases le_or_gt 0 (D a i) with h₁|h₁
    · exact add_nonneg (h.nn a i) (mul_nonneg hp.le h₁)
    · have hlow : t ≤ M a i := hl (a,i) (mem_filter.mpr ⟨mem_univ _,h₁⟩)
      rw [d.unit a i h₁]
      linarith
  · intro i
    simp only [step,sum_add_distrib,←mul_sum,d.row,h.row,mul_zero,add_zero]
  · intro a
    simp only [step,sum_add_distrib,←mul_sum,d.col,h.col,mul_zero,add_zero]
  · have eq (a : R) : energy G (step M D t a) =
        energy G (M a) + t*interaction G (M a) (D a) + t^2*energy G (D a) :=
      energy_affine G _ _ _
    simp only [eq,sum_add_distrib,←mul_sum]
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hp.le hg
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (sum_nonpos (s:=univ) fun a _=>hc a)
    linarith only [h.cost,h₁,h₂]
  · apply card_lt_card
    constructor
    · intro p h₁
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      by_cases he : D p.1 p.2=0
      · simpa only [step,he,mul_zero,add_zero] using (mem_filter.mp h₁).2
      · exact d.native _ _ he
    · intro sub
      have hh := (mem_filter.mp (sub (show q ∈ sites M from mem_filter.mpr ⟨mem_univ _,hp⟩))).2
      rw [step,d.unit _ _ hq'] at hh
      unfold t at hh
      linarith

end
end L128.Balance
#print axioms L128.Balance.companion
#print axioms L128.Balance.drop
