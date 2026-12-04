import Main_DensityFusionAverage

open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section

/-- An equal-mass decomposition of an unnormalised profile. The budget counts
each edge once and is summed over all pieces. -/
def Packing {I : Type} [Fintype I] (A : M I) (a : V I) (k : ℕ) (t B : ℝ) : Prop :=
  ∃ g : Fin k→V I,(∀ s i,0≤g s i) ∧ (∀ i,(∑ s,g s i)=a i) ∧
    (∀ s,(∑ i,g s i)=t) ∧ (∑ s,energy A (g s))≤B

variable {I : Type} [Fintype I]

def flipPair (k : ℕ) : Equiv.Perm (Fin k×Bool) where
  toFun := fun p=>(p.1,!p.2)
  invFun := fun p=>(p.1,!p.2)
  left_inv := by rintro ⟨i,b⟩;cases b <;> rfl
  right_inv := by rintro ⟨i,b⟩;cases b <;> rfl

theorem flipPair_free (k : ℕ) (s : Fin k×Bool) : flipPair k s≠s := by
  obtain ⟨i,b⟩ := s
  cases b <;> intro h <;> injection h <;> contradiction

theorem energy_pairs (A : M I) (sym : symm A) {S : Type} [Fintype S] (g : S→V I) (a : V I)
    (total : ∀ i,(∑ s,g s i)=a i) :
    (∑ s,∑ u,form A (g s) (g u))=2*energy A a := by
  classical
  have bil (f : V I) : (∑ u,form A f (g u))=form A f a := by
    have q := PentagonGluing.right_average (fun _ : S=>(1:ℝ)) A f g
    simpa [average,total] using q
  simp_rw [bil,fun s=>form_symm sym (g s) a]
  rw [bil];unfold energy R4Rounding.cost;ring

/-- Price a specific pairing under its original relabelled profiles. Both
orientations account for the factor two on cross terms. -/
theorem merge_prices (A : M I) (sym : symm A) {k : ℕ} (g : Fin k×Bool→V I)
    (σ : Equiv.Perm (Fin k×Bool)) :
    2*(∑ s : Fin k,energy A (fun i=>g (σ (s,false)) i+g (σ (s,true)) i)) =
    2*(∑ s,energy A (g s))+
      ∑ u,form A (g u) (g (relabelPartner (flipPair k) σ u)) := by
  classical
  have ep := Equiv.sum_comp σ (fun u=>energy A (g u))
  have cp := Equiv.sum_comp σ (fun u=>form A (g u) (g (relabelPartner (flipPair k) σ u)))
  rw [←ep,←cp,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,relabelPartner,Equiv.symm_apply_apply]
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro s _
  have split := R4Rounding.splitCost A sym (g (σ (s,false))) (g (σ (s,true))) 1 1
  simp only [one_mul,one_pow,mul_one] at split
  dsimp [flipPair]
  simp only [Bool.not_true,Bool.not_false]
  rw [form_symm sym (g (σ (s,true))) (g (σ (s,false)))]
  unfold energy at *
  linarith only [split]
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.flipPair_free
#print axioms SparseHalfSuite.CubicLaw.energy_pairs
#print axioms SparseHalfSuite.CubicLaw.merge_prices
