import Rigidity_PairPurchase

open Set
namespace SparseHalfSuite.Pairs
noncomputable section
variable {J : Type}

/-- If all feasible exterior purchases cost at least one fiftieth, their number
and both side masses are forced by the scalar inequality. -/
theorem one_or_three_pairs (u v : J → ℝ) (su : Summable u) (sv : Summable v)
    (hu : ∀ i, 0 < u i) (order : ∀ i, u i ≤ v i) (cap : ∀ i, v i ≤ 1/5)
    (room : 1/10 < ∑' i,u i) (total : (∑' i, (u i+v i)) ≤ 3/5)
    (two : ∀ i j, i ≠ j → (u i+v i)+(u j+v j) ≤ 2/5)
    (cost : ∀ z : J → ℝ, (∀ i, z i ∈ Icc 0 (u i)) → (∑' i,z i) = (∑' i,u i)-1/10 →
      1/50 ≤ ∑' i,v i*z i) :
    (Nonempty (J ≃ Fin 3) ∧ ∀ i, u i = 1/10 ∧ v i = 1/10) ∨
    (Nonempty (J ≃ Fin 1) ∧ ∀ i, u i = 1/5 ∧ v i = 1/5) := by
  classical
  obtain ⟨t,z,t0,tc,legal,mass,paid⟩ := exact_purchase u v su (fun i => (hu i).le)
    (fun i => (hu i).trans_le (order i)) cap room
  have lower := (cost z legal mass).trans_eq paid
  obtain ⟨same,profile⟩ := equality_profile u v su sv hu order cap total two t0 tc lower
  rcases profile with ⟨_,each,size⟩|⟨_,j,hj,only⟩
  · have const : u = fun _ => (1/10:ℝ) := funext each
    have finite : Finite J := by
      by_contra nf
      letI : Infinite J := not_finite_iff_infinite.mp nf
      rw [const] at su
      have zero := (summable_const_iff (1/10:ℝ)).mp su
      norm_num at zero
    letI := Fintype.ofFinite J
    have n : Fintype.card J = 3 := by
      rw [const,tsum_fintype] at size
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at size
      exact_mod_cast (show (Fintype.card J : ℝ) = 3 by linarith)
    exact Or.inl ⟨⟨Fintype.equivFinOfCardEq n⟩,fun i => ⟨each i,(same i).symm.trans (each i)⟩⟩
  · let iso : J ≃ Fin 1 := ⟨fun _ => 0,fun _ => j,fun i => (only i).symm,fun i => Subsingleton.elim _ _⟩
    exact Or.inr ⟨⟨iso⟩,fun i => by have h := only i;subst i;exact ⟨hj,(same j).symm.trans hj⟩⟩

end
end SparseHalfSuite.Pairs
#print axioms SparseHalfSuite.Pairs.one_or_three_pairs

