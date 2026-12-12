import Rigidity_HammingPurchase
open Finset
namespace SparseHalfSuite.CubePurchase
noncomputable section

theorem hamming_bound {a : Fin 8→ℝ} (pos : ∀ i,0≤a i) (cap : ∀ i,a i≤1/10)
    (total : ∑ i,a i=2/5) (i : Fin 8) (occupied : 0<a i) (bills : Bills a i) :
    2*a i+near a i≤1/5 := by
  let n := near a i
  let t := min n (1/5-a i)
  let r := 1/5-a i-t
  have n0 : 0≤n := sum_nonneg (fun j _=>by by_cases h : distance i j=1 <;> simp [h,pos j])
  have t0 : 0≤t := le_min n0 (by linarith [cap i])
  have tn : t≤n := min_le_left _ _
  have tl : t≤1/5-a i := min_le_right _ _
  have rr : 0≤r := sub_nonneg.mpr tl
  have room : r≤layer a i 2 := by
    have mass := layer_sum a i
    rw [total] at mass
    have top := cap ⟨7-i.val,by omega⟩
    rcases le_total n (1/5-a i) with h|h
    · dsimp [r,t];rw [min_eq_left h];dsimp [n] at *;linarith
    · dsimp [r,t];rw [min_eq_right h,sub_self];apply sum_nonneg;intro j _
      by_cases good : distance i j=2 <;> simp [good,pos j]
  obtain ⟨f,hf,mf,cf⟩ := buy_layer pos i 1 t0 tn
  obtain ⟨g,hg,mg,cg⟩ := buy_layer pos i 2 rr room
  let x (j : Fin 8) := (if j=i then a i else 0)+f j+g j
  have x0 j : 0≤x j := add_nonneg (add_nonneg (by split <;> first | exact pos i | rfl) (hf j).1) (hg j).1
  have xb j : x j≤a j := by
    have fmax := (hf j).2
    have gmax := (hg j).2
    by_cases self : j=i
    · subst j
      have z := (cube_metric.2.1 i i).2 rfl
      simp only [z] at fmax gmax
      simp [x];norm_num at fmax gmax;linarith
    · simp [x,self]
      by_cases one : distance i j=1
      · simp [one] at fmax gmax;linarith
      · simp [one] at fmax
        by_cases two : distance i j=2 <;> simp [two] at gmax <;> linarith [pos j]
  have q : ∑ j,x j=1/5 := by simp [x,sum_add_distrib,mf,mg,r]
  have pay := bills x (fun j=>⟨x0 j,xb j⟩) q
  have paid : (∑ j,(distance i j:ℝ)*x j)=t+2*r := by
    simp only [x,mul_add,sum_add_distrib,cf,cg,mul_ite,mul_zero]
    simp [show distance i i=0 from (cube_metric.2.1 i i).2 rfl]
  rw [paid] at pay
  by_cases small : n≤1/5-a i
  · have eq : t=n := min_eq_left small
    change 2*a i+n≤1/5
    dsimp [r] at pay;linarith
  · have eq : t=1/5-a i := min_eq_right (le_of_not_ge small)
    dsimp [r] at pay;linarith

end
end SparseHalfSuite.CubePurchase
#print axioms SparseHalfSuite.CubePurchase.hamming_bound
