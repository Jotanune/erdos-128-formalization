import Main_Core
import Cayley_Regular
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- A relative neighborhood on the finite closed simplex, written in coordinates. -/
def LocalMaximum (A : M ι) (w : V ι) : Prop :=
  ∃ r : ℝ,0<r ∧ ∀ p,capacities p → (∀ i,|p i-w i|<r) → beta A p≤beta A w

omit [Nonempty ι] in
theorem weighted_restore {A : M ι} (hs : symm A) {w q : V ι} (hw : capacities w) (hq : capacities q)
    {e : ℝ} (e0 : 0≤e) (e1 : e<1) (remain : ∀ i, e*q i≤w i)
    (localBound : beta A (fun i=>(w i-e*q i)/(1-e)) ≤ beta A w)
    {m : ℝ} (limit : ∀ i,row A q i≤m) :
    beta A w ≤ (1-e)^2*beta A w+(e/2)^2*energy A q+((1-e)*(e/2))*(m/2) := by
  let p := fun i=>(w i-e*q i)/(1-e)
  have den : 0<1-e := sub_pos.mpr e1
  have hp : capacities p := by
    refine ⟨fun i=>div_nonneg (sub_nonneg.mpr (remain i)) den.le,?_⟩
    simp [p,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib,←Finset.mul_sum,hw.2,hq.2,den.ne']
  obtain ⟨f,hf,ef,_⟩ := optimum A hp
  let g := fun i=>(1-e)*f i+(e/2)*q i
  have hg : g ∈ halves w := by
    refine ⟨fun i=>⟨add_nonneg (mul_nonneg den.le (hf.1 i).1) (mul_nonneg (by linarith : 0≤e/2) (hq.1 i)),?_⟩,?_⟩
    · have h := (le_div_iff₀ den).mp (hf.1 i).2
      dsimp [g];nlinarith only [h,mul_nonneg e0 (hq.1 i)]
    · simp [g,Finset.sum_add_distrib,←Finset.mul_sum,hf.2,hq.2];ring
  have cross : form A f q≤m/2 := by
    calc
      _ ≤ ∑ i,f i*m := sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (limit i) (hf.1 i).1)
      _ = _ := by rw [←sum_mul,hf.2];ring
  have val := R4Rounding.splitCost A hs f q (1-e) (e/2)
  change energy A g=(1-e)^2*energy A f+(e/2)^2*energy A q+((1-e)*(e/2))*form A f q at val
  have up : energy A f ≤ beta A w := ef ▸ localBound
  exact (beta_le hw hg).trans (val ▸ add_le_add
    (add_le_add_right (mul_le_mul_of_nonneg_left up (sq_nonneg _)) _)
    (mul_le_mul_of_nonneg_left cross (mul_nonneg den.le (by linarith : 0≤e/2))))

/-- First variation in every probability direction. The restored half uses q/2, so the
quadratic term in q disappears to first order without selecting a continuous minimizer. -/
theorem first_variation {A : M ι} (hs : symm A) {w q : V ι} (hw : capacities w)
    (interior : ∀ i,0<w i) (maximum : LocalMaximum A w) (hq : capacities q)
    {m : ℝ} (limit : ∀ i,row A q i≤m) : 8*beta A w≤m := by
  classical
  obtain ⟨r,r0,localMax⟩ := maximum
  obtain ⟨v,_,vmin⟩ := Finset.exists_min_image univ w univ_nonempty
  let s := min (w v/2) (min (r/4) (1/4))
  have sp : 0<s := lt_min (half_pos (interior v)) (lt_min (by positivity) (by norm_num))
  have sc : s≤1/4 := (min_le_right _ _).trans (min_le_right _ _)
  have sr : s≤r/4 := (min_le_right _ _).trans (min_le_left _ _)
  have sw : s≤w v/2 := min_le_left _ _
  have bound {p : V ι} (hp : capacities p) (i : ι) : p i≤1 :=
    hp.2 ▸ single_le_sum (fun j _=>hp.1 j) (mem_univ i)
  have deriv : s*(2*beta A w-m/4) ≤ 0 := by
    apply firstOrder _ (s^2*(-beta A w-energy A q/4+m/4))
    intro t ht ht1
    let e := t*s
    have e0 : 0≤e := mul_nonneg ht sp.le
    have es : e≤s := mul_le_of_le_one_left sp.le ht1
    have den : 0<1-e := by linarith
    have remain i : e*q i≤w i := by
      have := mul_le_of_le_one_right e0 (bound hq i)
      linarith [vmin i (mem_univ i),interior v]
    let p : V ι := fun i=>(w i-e*q i)/(1-e)
    have hp : capacities p := by
      refine ⟨fun i=>div_nonneg (sub_nonneg.mpr (remain i)) den.le,?_⟩
      simp [p,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib,←Finset.mul_sum,hw.2,hq.2,den.ne']
    have close i : |p i-w i|<r := by
      have formula : p i-w i = e*(w i-q i)/(1-e) := by dsimp [p];field_simp;ring
      rw [formula,abs_lt,lt_div_iff₀ den,div_lt_iff₀ den]
      have dw := mul_le_mul_of_nonneg_left (bound hw i) e0
      have dq := mul_le_mul_of_nonneg_left (bound hq i) e0
      have pr := mul_le_mul_of_nonneg_left (show e≤1/4 by linarith) r0.le
      constructor <;> nlinarith only [dw,dq,pr,r0,sr,es,
        mul_nonneg e0 (hw.1 i),mul_nonneg e0 (hq.1 i)]
    have cost := weighted_restore hs hw hq e0 (by linarith) remain (localMax p hp close) limit
    dsimp [e] at cost
    nlinarith only [cost]
  by_contra! h
  exact (not_lt_of_ge deriv) (mul_pos sp (by linarith))

theorem balance {A : M ι} (hs : symm A) {w q : V ι} (hw : capacities w)
    (pos : ∀ i,0<w i) (hm : LocalMaximum A w) (hq : capacities q) :
    8*beta A w≤univ.sup' univ_nonempty (row A q) :=
  first_variation hs hw pos hm hq (fun i=>Finset.le_sup' _ (mem_univ i))

theorem ordinary_degree {A : M ι} (hs : symm A) {w : V ι} (hw : capacities w)
    (pos : ∀ i,0<w i) (hm : LocalMaximum A w) (counter : 1/50<beta A w)
    (Δ : ℝ) (degree : ∀ i,row A (fun _=>1) i≤Δ) : 4/25 < Δ/Regular.orderR ι := by
  have hn : 0<Regular.orderR ι := by exact_mod_cast Fintype.card_pos
  have limit i : row A (Regular.uniform ι) i≤Δ/Regular.orderR ι := by
    have h := degree i
    simp only [row,mul_one] at h
    simpa [row,Regular.uniform,div_eq_mul_inv,←Finset.sum_mul] using
      (div_le_div_of_nonneg_right h hn.le)
  have h := first_variation hs hw pos hm Regular.uniform_capacity limit
  linarith

end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.weighted_restore
#print axioms SparseHalfSuite.Balance.first_variation
#print axioms SparseHalfSuite.Balance.balance
#print axioms SparseHalfSuite.Balance.ordinary_degree
