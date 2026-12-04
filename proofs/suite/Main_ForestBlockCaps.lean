import Main_ForestBlockFields
import Main_ForestBoxDual
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem minimum_block_caps (P : M X) (G : M Y) (R : X→Y→Bool) (π : V X) (ν : V Y)
    (p : capacities π) {x y α : ℝ} (xp : 0<x) (yp : 0<y) :
    let A := blockGraph P G (fun a i=>bit (R a i))
    let w := mixedMass x y π ν
    R4Sphere.TF A →
    (∀ S,insideCost A w firstShore ≤ insideCost A w S) → (∀ z,row A w z≤α) →
    (∀ a,0<π a → x*row P π a≤α/2) ∧ (∀ i,0<ν i → row G ν i≤(α/2)/y) ∧
    (∀ a,y*average ν (fun i=>bit (R a i))≤α) := by
  intro A w tf minimum bound
  let S : Finset (X⊕Y) := firstShore
  let ξ := leftMass (Y:=Y) (fun a=>x*π a)
  let η := rightLaw (X:=X) ν
  have shores := first_capacity x y π ν
  have right : shore w Sᶜ=(fun z=>y*η z) := by
    rw [shores.2];funext z;cases z <;> simp [rightLaw,η]
  have field := block_price_fields P G R π ν xp
  have full z : row A w z=row A ξ z+y*row A η z := by
    dsimp only [w];rw [←normalized_small_shore π ν x y];unfold row
    simp only [ξ,η,mul_add,sum_add_distrib,mul_sum]
    congr 1;apply sum_congr rfl;intro j _;ring
  have rev : ∀ U,insideCost A w Sᶜ ≤ insideCost A w U := by
    intro U;have eq : insideCost A w Sᶜ=insideCost A w S := by simp [insideCost,add_comm]
    rw [eq];exact minimum U
  have scale z : row A (shore w Sᶜ) z=y*row A η z := by
    rw [right];unfold row;rw [mul_sum];apply sum_congr rfl;intro j _;ring
  refine ⟨?_,?_,?_⟩
  · intro a ha
    have pos : 0<w (.inl a) := mul_pos xp ha
    have outside : Sum.inl a∉Sᶜ := by simp [S,firstShore]
    have flip := mincut_crossing tf.symmetry (tf.diagonal _) outside pos rev
    rw [scale,full] at flip
    have cap := bound (.inl a);rw [full] at cap
    rw [←field.2.2];linarith only [cap,flip]
  · intro i hi
    have pos : 0<w (.inr i) := mul_pos yp hi
    have outside : Sum.inr i∉S := by simp [S,firstShore]
    have flip := mincut_crossing tf.symmetry (tf.diagonal _) outside pos minimum
    rw [shores.1,full] at flip
    change row A ξ (.inr i)+y*row A η (.inr i)≤2*row A ξ (.inr i) at flip
    have cap := bound (.inr i);rw [full] at cap
    apply (le_div_iff₀ yp).mpr;rw [←field.1]
    linarith only [cap,flip]
  · intro a
    have nn : 0≤row A ξ (.inl a) := sum_nonneg (fun z _=>mul_nonneg
      (by rcases tf.entries (.inl a) z with h|h <;> simp [h])
      (by cases z with
          | inl b => exact mul_nonneg xp.le (p.1 b)
          | inr i => exact le_rfl))
    have cap := bound (.inl a);rw [full] at cap
    have f := row_at_mark P G R ν a
    change row A η (.inl a)=_ at f
    rw [←f];linarith only [cap,nn]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.minimum_block_caps
