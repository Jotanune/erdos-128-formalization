import Balance.Reciprocal
import Balance.Space

/- Choose a root by the reciprocal degrees in its neighbourhood.
   Zero weights are allowed. The division convention at an isolated
   site can only decrease the mean used to choose the root. -/
namespace L128.Balance
open Erdos128 L128.Selection L128.Universal L128.Universal.Fill Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

def rev (G : SimpleGraph V) (w : V → ℝ) (i : V) :=
  weightedDegree G (fun x => w x/weightedDegree G w x) i

theorem rev_sum (G : SimpleGraph V) (hw : Normalized w) :
    ∑ i,w i*rev G w i ≤ 1 := by
  unfold rev
  rw [←interaction_eq_degree_sum,interaction_symm,interaction_eq_degree_sum]
  apply le_trans _ hw.2.le
  apply sum_le_sum
  intro i _
  by_cases hd : weightedDegree G w i=0
  · rw [hd,mul_zero];exact hw.1 i
  · exact (div_mul_cancel₀ _ hd).le

theorem rev_local (G : SimpleGraph V) (w : V → ℝ) (i : V) :
    rev G w i = ∑ j,side G w i j/weightedDegree G w j := by
  simp only [rev,weightedDegree,side,restricted,neighborSites,Set.mem_setOf,ite_div,zero_div]

theorem root (G : SimpleGraph V) (hw : Normalized w) :
    ∃ i, 0 < w i ∧ rev G w i ≤ guard (2*energy G w) (weightedDegree G w i) := by
  let f (i : V) := guard (2*energy G w) (weightedDegree G w i)
  have he : ∑ i,w i*f i = 1 := by
    have pt (i : V) : w i*f i =
        w i+15/2*(w i*weightedDegree G w i) - (15/2*(2*energy G w))*w i := by
      unfold f guard
      ring
    simp only [pt,sum_sub_distrib,sum_add_distrib,←mul_sum,hw.2,weighted_degree_average]
    ring
  have pos : ∃ v, 0 < w v := by
    by_contra! h
    have h₀ : ∑ i,w i ≤ 0 := sum_nonpos fun i _=>h i
    linarith only [h₀,hw.2]
  by_contra! h
  have ht : ∑ i,w i*f i < ∑ i,w i*rev G w i := by
    apply sum_lt_sum
    · intro i _
      rcases (hw.1 i).eq_or_lt with h₀|h₀
      · simp only [←h₀,zero_mul,le_refl]
      · exact (mul_lt_mul_of_pos_left (h i h₀) h₀).le
    · obtain ⟨i,hi⟩ := pos
      exact ⟨i,mem_univ i,mul_lt_mul_of_pos_left (h i hi) hi⟩
  exact (not_lt.mpr ((rev_sum G hw).trans_eq he.symm)) ht

theorem neighbour_pos (hw : Normalized w) {i j : V} (he : G.Adj i j) :
    w i ≤ weightedDegree G w j := by
  unfold weightedDegree
  apply le_trans _ (single_le_sum (a:=i) _ (mem_univ i))
  · simp [he.symm]
  · intro x _
    split_ifs
    · exact hw.1 x
    · exact le_rfl

theorem cauchy {i : V} (tf : TriangleFree G) (hw : Normalized w) (hi : 0 < w i)
    (hu : 1/4 ≤ 2*energy G w)
    (hg : rev G w i ≤ guard (2*energy G w) (weightedDegree G w i)) :
    let T := interaction G (side G w i) (outside G w i)
    let d := weightedDegree G w i
    0 < T ∧ 0 ≤ guard (2*energy G w) d ∧ d^2 ≤ T*guard (2*energy G w) d := by
  intro T d
  let A := side G w i
  let D := weightedDegree G w
  have hs := neigh_split tf hw.1 hw.2 i
  have ha : ∑ j,A j=d := hs.massA
  have he : ∑ j,A j*D j=T := hs.cross.symm
  have hb : ∑ j,A j/D j=rev G w i := (rev_local G w i).symm
  have hpos : 0 ≤ rev G w i := by
    rw [←hb]
    exact sum_nonneg fun j _ => div_nonneg (hs.left j) (degree_range G hw.1 hw.2 j).1
  have hm := hpos.trans hg
  have hd : 0 < d := by unfold guard at hm;unfold d;linarith
  have hT : 0 < T := by
    apply lt_of_lt_of_le (mul_pos hd hi)
    rw [←ha,←he,sum_mul]
    apply sum_le_sum
    intro j _
    by_cases hj : G.Adj i j
    · exact mul_le_mul_of_nonneg_left (neighbour_pos hw hj) (hs.left j)
    · simp [A,side,restricted,neighborSites,hj]
  have hpt (j : V) : 0 ≤ (A j/D j)*T^2 - A j*(2*d*T) + (A j*D j)*d^2 := by
    by_cases hj : G.Adj i j
    · have hD : 0 < D j := hi.trans_le (neighbour_pos hw hj)
      have H := mul_nonneg (div_nonneg (show 0 ≤ A j from hs.left j) hD.le)
        (sq_nonneg (T-d*D j))
      refine H.trans_eq ?_
      field_simp
      ring
    · simp [A,side,restricted,neighborSites,hj]
  have hx := sum_nonneg (s:=univ) (fun j _=>hpt j)
  rw [sum_add_distrib,sum_sub_distrib,←sum_mul,←sum_mul,←sum_mul,hb,ha,he] at hx
  refine ⟨hT,hm,le_trans ?_ (mul_le_mul_of_nonneg_left hg hT.le)⟩
  apply le_of_mul_le_mul_left _ hT
  linarith only [hx]

end
end L128.Balance
#print axioms L128.Balance.rev_sum
#print axioms L128.Balance.root
#print axioms L128.Balance.cauchy
