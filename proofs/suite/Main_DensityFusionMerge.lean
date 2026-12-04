import Main_DensityFusionPack

open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section

/-- Merge a certified partition into pairs on the same capacity vector. -/
theorem merge_packing {I : Type} [Fintype I] (A : M I) (sym : symm A) (a : V I)
    {k : ℕ} (size : 2≤k) {t c : ℝ} (hc : c≤1/2)
    (budget : energy A a≤k*t^2/2)
    (small : Packing A a (2*k) (t/2) (c*(t/2)^2)) :
    Packing A a k t ((1/3+c/6)*t^2) := by
  classical
  obtain ⟨parts,nn,total,mass,bill⟩ := small
  let S := Fin k×Bool
  have card : Fintype.card S=2*k := by simp [S,mul_comm]
  let e : S ≃ Fin (2*k) := Fintype.equivOfCardEq (by simpa using card)
  let g (s : S) := parts (e s)
  have agg i : (∑ s,g s i)=a i := (e.sum_comp (fun j=>parts j i)).trans (total i)
  have within : (∑ s,energy A (g s))≤c*(t/2)^2 := (e.sum_comp (fun j=>energy A (parts j))).le.trans bill
  have diag : (∑ s,form A (g s) (g s))=2*(∑ s,energy A (g s)) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun s _=>by unfold energy R4Rounding.cost; ring
  obtain ⟨σ,price⟩ := exists_partner_price (flipPair k) (flipPair_free k)
    (fun s u=>form A (g s) (g u)) (by change 1<Fintype.card S;rw [card];omega)
  have den : ((((Fintype.card S-1:ℕ):ℝ)))=2*(k:ℝ)-1 := by
    rw [card,Nat.cast_sub (by omega : 1≤2*k)];push_cast;ring
  rw [energy_pairs A sym g a agg,diag,den] at price
  let h (s : Fin k) (i : I) := g (σ (s,false)) i+g (σ (s,true)) i
  have merged := merge_prices A sym g σ
  have bounded := merge_cost_bound (m:=(k:ℝ)) (by exact_mod_cast size) hc within budget
  refine ⟨h,fun s i=>add_nonneg (nn _ _) (nn _ _),?_,?_,?_⟩
  · intro i
    have H := (Equiv.sum_comp σ (fun u=>g u i)).trans (agg i)
    rw [Fintype.sum_prod_type] at H
    simpa [h,Fintype.sum_bool,add_comm] using H
  · intro s
    change (∑ i,(g (σ (s,false)) i+g (σ (s,true)) i))=t
    rw [sum_add_distrib,mass _,mass _];ring
  · change (∑ s,energy A (fun i=>g (σ (s,false)) i+g (σ (s,true)) i))≤_
    have scale : (2*energy A a-2*(∑ s,energy A (g s)))/(2*(k:ℝ)-1)=
        2*((energy A a-(∑ s,energy A (g s)))/(2*(k:ℝ)-1)) := by ring
    rw [scale] at price
    linarith only [merged,price,bounded]

end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.merge_packing
