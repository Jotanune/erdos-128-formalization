import Balance.Cuts.Data
import Balance.Gram.Blocks

/- Integer comparison of the two independently reconstructed columns.
   The 107 inequalities use the same seven-position chart. -/
namespace L128.Balance
open Erdos128 Host Host.Plain Flags Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem signs : each book7.size (fun j =>
    decide (30240000000*Gram.costs j + 3600000000000000*Cuts.costs j < 0)) = true := by
  decide +kernel

theorem sign (j : ℕ) (hj : j < book7.size) :
    30240000000*(Gram.costs j:ℝ) + 3600000000000000*(Cuts.costs j:ℝ) < 0 := by
  have hh := decide_eq_true_eq.mp (each_iff.mp signs j hj)
  exact_mod_cast hh

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

theorem conflict (tf : TriangleFree G) (hw : Normalized w)
    (hg : 0 ≤ ∑ j ∈ range book7.size, (plain tf).P w j * (Gram.costs j:ℝ))
    (hc : 0 ≤ ∑ j ∈ range book7.size, (plain tf).P w j * (Cuts.costs j:ℝ)) : False := by
  let c := plain tf
  let X (j : ℕ) := 30240000000*(Gram.costs j:ℝ) + 3600000000000000*(Cuts.costs j:ℝ)
  have hm : ∑ j ∈ range book7.size, c.P w j = 1 := by
    simpa only [mul_one] using (c.average w (fun _=>1)).trans
      (lawMean_const (normalized_iid hw 7) 1)
  have hh : ∃ j ∈ range book7.size, 0 < c.P w j := by
    by_contra! h
    linarith only [hm,sum_nonpos h]
  have hn : ∑ j ∈ range book7.size, c.P w j * X j < ∑ _j ∈ range book7.size, (0:ℝ) := by
    apply sum_lt_sum
    · exact fun j hj => mul_nonpos_of_nonneg_of_nonpos (c.nonneg hw j) (sign j (mem_range.mp hj)).le
    · obtain ⟨j,hj,hp⟩ := hh
      exact ⟨j,hj,mul_neg_of_pos_of_neg hp (sign j (mem_range.mp hj))⟩
  have hx (j : ℕ) : c.P w j * X j =
      30240000000*((plain tf).P w j*Gram.costs j)+3600000000000000*((plain tf).P w j*Cuts.costs j) := by
    unfold c X
    ring
  simp only [hx,sum_add_distrib,←mul_sum,sum_const_zero] at hn
  linarith only [hn,hg,hc]

end
end L128.Balance
#print axioms L128.Balance.signs
#print axioms L128.Balance.conflict
