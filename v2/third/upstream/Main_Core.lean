import HalfStability
open Finset R3Spectral
namespace SparseHalfSuite
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def atom (v : ι) : V ι := fun i => if i = v then 1 else 0
theorem atom_row (A : M ι) (v : ι) (g : V ι) : form A (atom v) g = row A g v := by
  classical
  simp [form,atom,ite_mul]
theorem atom_cost (A : M ι) (v : ι) (hd : A v v = 0) : energy A (atom v) = 0 := by
  simp [energy,R4Rounding.cost,atom_row,row,atom,mul_ite,hd]

/-- Delete mass at a positive site, normalize, take a minimizing half, then restore half
of the deleted mass at that site. All weight vectors are on the same closed simplex. -/
theorem deletion {A : M ι} (hs : symm A) (h0 : ∀ i j, 0 ≤ A i j) {w : V ι}
    (hw : capacities w) (hm : ∀ p, capacities p → beta A p ≤ beta A w)
    (v : ι) (hd : A v v = 0) {e : ℝ} (he : 0 < e) (hev : e < w v) :
    beta A w ≤ (1-e)^2*beta A w + e/2*row A w v := by
  classical
  have w1 : w v ≤ 1 := hw.2 ▸ single_le_sum (fun i _ => hw.1 i) (mem_univ v)
  have den : 0 < 1-e := by linarith
  let p : V ι := fun i => (1-e)⁻¹*(w i-e*atom v i)
  have cp i : 0 ≤ w i-e*atom v i := by
    by_cases h : i=v
    · subst i; simp [atom]; linarith
    · simpa [atom,h] using hw.1 i
  have pp : capacities p := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr den.le) (cp i),?_⟩
    simp [p,← Finset.mul_sum,Finset.sum_sub_distrib,atom,mul_ite,hw.2,den.ne']
  obtain ⟨f,hf,ef,_⟩ := optimum A pp
  let g : V ι := fun i => (1-e)*f i
  let k : V ι := fun i => 1*g i + (e/2)*atom v i
  have gp i : g i ≤ w i-e*atom v i := by
    have := mul_le_mul_of_nonneg_left (hf.1 i).2 den.le
    simpa [g,p,← mul_assoc,den.ne'] using this
  have g0 i : 0 ≤ g i := mul_nonneg den.le (hf.1 i).1
  have a0 i : 0 ≤ atom v i := by simp [atom]; positivity
  have gw i : g i ≤ w i := by linarith [gp i,mul_nonneg he.le (a0 i)]
  have kh : k ∈ halves w := by
    refine ⟨fun i => ⟨add_nonneg (mul_nonneg zero_le_one (g0 i))
      (mul_nonneg (half_pos he).le (a0 i)),?_⟩,?_⟩
    · dsimp [k];linarith [gp i,mul_nonneg he.le (a0 i)]
    · simp [k,g,Finset.sum_add_distrib,← Finset.mul_sum,atom,hf.2];ring
  have ge : energy A g = (1-e)^2*energy A f := by
    simpa [g] using R4Rounding.splitCost A hs f f (1-e) 0
  have ke := R4Rounding.splitCost A hs g (atom v) 1 (e/2)
  change energy A k = _ at ke
  rw [show R4Rounding.cost A (atom v) = 0 from atom_cost A v hd,
      form_symm hs g (atom v),atom_row] at ke
  have up := mul_le_mul_of_nonneg_left (ef ▸ hm p pp : energy A f ≤ beta A w) (sq_nonneg (1-e))
  have rr := mul_le_mul_of_nonneg_left (row_mono h0 gw v) (half_pos he).le
  simp only [one_pow,one_mul,mul_zero,add_zero] at ke
  change energy A k = energy A g + e/2*row A g v at ke
  rw [ge] at ke
  exact (beta_le (A:=A) hw kh).trans (ke ▸ add_le_add up rr)

theorem maximizer_degree_floor {A : M ι} (hs : symm A) (h0 : ∀ i j, 0 ≤ A i j)
    {w : V ι} (hw : capacities w) (hm : ∀ p, capacities p → beta A p ≤ beta A w)
    (v : ι) (hd : A v v = 0) (hv : 0 < w v) : 4*beta A w ≤ row A w v := by
  let s := w v/2
  have sp : 0<s := half_pos hv
  have dir : s*(2*beta A w-row A w v/2) ≤ 0 := by
    apply firstOrder _ (-(s^2)*beta A w)
    intro t ht ht1
    rcases eq_or_lt_of_le ht with h|ht'
    · subst t;ring_nf; rfl
    have st : 0 < t*s := mul_pos ht' sp
    have small : t*s < w v := by
      have := mul_le_mul_of_nonneg_right ht1 sp.le
      dsimp [s] at *; linarith
    have bound := deletion hs h0 hw hm v hd st small
    nlinarith only [bound]
  by_contra! h
  exact (not_lt_of_ge dir) (mul_pos sp (by linarith))

theorem crossing_floor {T M x y W d : ℝ} (hx : 0<x) (tar : T≤M)
    (degree : 4*M≤x*W+y*d) (mincut : y*d≤x*W) :
    4*T≤x*W+y*d ∧ 2*T/x≤W := by
  constructor
  · linarith
  · apply (div_le_iff₀ hx).mpr; nlinarith only [degree,tar,mincut]

end
end SparseHalfSuite
#print axioms SparseHalfSuite.atom_row
#print axioms SparseHalfSuite.atom_cost
#print axioms SparseHalfSuite.deletion
#print axioms SparseHalfSuite.maximizer_degree_floor
#print axioms SparseHalfSuite.crossing_floor
