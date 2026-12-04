import Main_ReducedPrices
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- At the upper cut-cost endpoint the reduced price keeps every purchase feasible.
The slack charged to the mean and to the consumption is the same. -/
theorem reduced_price_on_cut (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w) (S : Finset I)
    (minimum : ∀ t,insideCost A w S ≤ insideCost A w t)
    {x y T cap P : ℝ} (xp : 0<x) (yp : 1/2<y)
    (mx : ∑ i,shore w S i=x) (my : ∑ i,shore w Sᶜ i=y)
    (ic : insideCost A w S≤cap) (above : energy A w≤P) (budget : 3*cap≤P) (bad : T≤beta A w) :
    let X := shore w S
    let ν i := shore w Sᶜ i/y
    let c₀ i := row A X i/y
    let d := row A ν
    let j := energy A (shore w Sᶜ)
    let i := insideCost A w S
    ∃ c : V I, (∀ v,0<ν v → d v≤c v ∧ c v≤c₀ v) ∧ average ν c≤(P-cap)/y^2 ∧
      average ν (fun v=>c₀ v-c v)≤(cap-i)/y^2 ∧
      ∀ g : V I,(∀ v,0≤g v ∧ g v≤ν v) → (∑ v,g v)=1-1/(2*y) →
      (T-cap+j)/y^2≤energy A g+∑ v,g v*c v := by
  intro X ν c₀ d j i
  have y0 : 0<y := by linarith
  have y2 : 0<y^2 := sq_pos_of_pos y0
  obtain ⟨total,_,law,first,second⟩ := priced_moments A tf.symmetry hw S mx my xp y0
  have flip := minimum_support_price A tf w S minimum xp y0
  have dc z : d z=row A (shore w Sᶜ) z/y := by
    unfold d row ν;rw [div_eq_mul_inv,sum_mul];apply sum_congr rfl;intro v _;ring
  have avgd : average ν d=2*j/y^2 := by
    change (∑ z,ν z*d z)=_;simp_rw [dc];exact first
  have avgc : average ν c₀=(energy A w-i)/y^2 := by
    have h := Finset.sum_congr (s₁:=univ) rfl (fun z _=>show ν z*c₀ z=(x/y)*(ν z*(row A X z/x)) by dsimp [c₀];field_simp;ring)
    change (∑ z,ν z*c₀ z)=_;rw [h,←mul_sum]
    change x/y*(∑ z,ν z*(row A X z/x))=_
    rw [second];field_simp;ring
  have inside : 0≤energy A X := by
    have x0 := shore_nonneg hw S
    exact div_nonneg (sum_nonneg (fun z _=>mul_nonneg (x0 z) (sum_nonneg (fun v _=>mul_nonneg
      (by rcases tf.entries z v with z|z <;> simp [z]) (x0 v))))) (by norm_num)
  have cut : energy A X+j=i := rfl
  have space : average ν d≤(P-cap)/y^2 := by
    rw [avgd];apply div_le_div_of_nonneg_right _ y2.le
    change i≤cap at ic;linarith only [budget,inside,cut,ic]
  have allowance : average ν c₀-(P-cap)/y^2≤(cap-i)/y^2 := by
    rw [avgc,←sub_div];apply div_le_div_of_nonneg_right _ y2.le;linarith only [above]
  obtain ⟨c,ordered,ceiling,reserve⟩ := reduced_price_exists ν d c₀ law flip space allowance
    (div_nonneg (sub_nonneg.mpr ic) y2.le)
  refine ⟨c,ordered,ceiling,reserve,?_⟩
  intro g box quota
  have restore : (fun v=>X v+y*ν v)=w := by
    have row : (fun v=>X v+y*ν v)=(fun v=>X v+shore w Sᶜ v) := by funext v;dsimp [ν];field_simp
    rw [row];exact shore_decomposition w S
  have quotaPay := (physical_quota A tf.symmetry X ν (shore_nonneg hw S) law y0 (by linarith only [mx,total]) (restore ▸ bad) g box).2 quota
  have price : form A g X/y=∑ v,g v*c₀ v := by
    unfold form c₀;rw [div_eq_mul_inv,sum_mul];apply sum_congr rfl;intro v _;ring
  rw [price] at quotaPay
  have paid := reduced_purchase ν c₀ c g law box (fun v p=>(ordered v p).2) reserve quotaPay
  apply le_trans _ paid
  apply le_of_eq;rw [←sub_div];congr 1;linarith only [cut]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.reduced_price_on_cut
