import Rigidity_Scalar
namespace SparseHalfSuite.Pairs
noncomputable section
variable {J : Type}

/-- Saturation of the countable dual forces balance in every pair and leaves
exactly the one-pair or three-pair mass profile. -/
theorem equality_profile (u v : J → ℝ) (su : Summable u) (sv : Summable v)
    (hu : ∀ j, 0 < u j) (order : ∀ j, u j ≤ v j) (cap : ∀ j, v j ≤ 1/5)
    (total : (∑' j, (u j + v j)) ≤ 3/5)
    (two : ∀ i j, i ≠ j → (u i+v i)+(u j+v j) ≤ 2/5)
    {t : ℝ} (t0 : 0 < t) (tc : t ≤ 1/5)
    (dual : 1/50 ≤ (∑' j, u j * min t (v j))-t/10) :
    (∀ j, u j = v j) ∧
    ((t = 1/10 ∧ (∀ j, u j = 1/10) ∧ ∑' j, u j = 3/10) ∨
     (t = 1/5 ∧ ∃ j, u j = 1/5 ∧ ∀ i, i=j)) := by
  let x := fun j => 5*(u j+v j)
  let a := fun j => u j * min t (v j)
  let b := fun j => ((u j+v j)/2) * min t ((u j+v j)/2)
  have vn j : 0 ≤ v j := (hu j).le.trans (order j)
  have x0 j : 0 < x j := by dsimp [x];linarith [hu j,order j]
  have xc j : x j ≤ 2 := by dsimp [x];linarith [order j,cap j]
  have xs : Summable x := (su.add sv).mul_left 5
  have xsum : (∑' j, x j) = 5*((∑' j,u j)+(∑' j,v j)) := by
    simp [x,tsum_mul_left,su.tsum_add sv]
  have guard : (∑' j, x j) ≤ 3 := by rw [su.tsum_add sv] at total; linarith
  have limit := scalar x (10*t) (by positivity) (by linarith) x0 xc
    (fun i j ne => by dsimp [x]; linarith [two i j ne]) xs guard
  have scale j : x j * min (10*t) (x j) = 100*b j := by
    have e : x j = 10*((u j+v j)/2) := by dsimp [x];ring
    rw [e,← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤10)]
    dsimp [b];ring
  have eqbill : (∑' j, x j * min (10*t) (x j)) = 100*∑' j,b j := by simp_rw [scale,tsum_mul_left]
  have mid0 j : 0 ≤ (u j+v j)/2 := by linarith [hu j,order j]
  have bs : Summable b := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (mid0 j) (le_min t0.le (mid0 j)))
    (fun j => mul_le_mul_of_nonneg_left (min_le_left _ _) (mid0 j))
    (((su.add sv).div_const 2).mul_right t)
  have as' : Summable a := Summable.of_nonneg_of_le (fun j => mul_nonneg (hu j).le (le_min t0.le (vn j)))
    (fun j => mul_le_mul_of_nonneg_left (min_le_left _ _) (hu j).le) (su.mul_right t)
  have cmp j : a j ≤ b j := by
    rcases (order j).lt_or_eq with lt|eq
    · exact (balance_pair (hu j).le lt t0).le
    · simp [a,b,eq,show (v j+v j)/2=v j by ring]
  have left := as'.tsum_le_tsum cmp bs
  change 1/50 ≤ (∑' j,a j)-t/10 at dual
  have bound := limit.1
  rw [eqbill] at bound
  have same : ∀ j, u j = v j := by
    intro j
    by_contra ne
    have strict := as'.tsum_lt_tsum cmp (balance_pair (hu j).le (lt_of_le_of_ne (order j) ne) t0) bs
    linarith
  have cases := limit.2 (by rw [eqbill];linarith)
  refine ⟨same,?_⟩
  rcases cases with ⟨st,one,size⟩|⟨st,j,hj,only⟩
  · have eq : u=v := funext same
    have mass : (∑' j, u j)=3/10 := by rw [← eq] at xsum;linarith
    exact Or.inl ⟨by linarith,fun j => by have h := one j;dsimp [x] at h; rw [← same j] at h;linarith,mass⟩
  · exact Or.inr ⟨by linarith,j,by dsimp [x] at hj;rw [← same j] at hj;linarith,only⟩

end
end SparseHalfSuite.Pairs
#print axioms SparseHalfSuite.Pairs.equality_profile

