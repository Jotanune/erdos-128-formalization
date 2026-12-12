import Main_SiteMoments
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section

theorem priced_tail {p q k μ e z total target d : ℝ} (pq : p+q=1) (p0 : 0<p) (q0 : 0<q)
    (low : d≤q → e≤μ-k*(1-d)^2 ∧ target*q≤exteriorBill μ e z total 1 ((q-d)/(1-d)))
    (high : q≤d → target*q*d≤q*z) :
    let C := (total+μ-target-k*p^2)/p
    let w := max 0 (q-d)
    target*d-C*w+k*w^2≤z := by
  dsimp only
  by_cases small : d≤q
  · rw [max_eq_right (by linarith)]
    let t := (q-d)/(1-d)
    have den : 0<1-d := by linarith
    have nonneg : 0≤t := div_nonneg (sub_nonneg.mpr small) den.le
    have one : t≤1 := (div_le_one den).mpr (by linarith)
    have residue : 1-t=p/(1-d) := by dsimp [t];field_simp;linarith
    obtain ⟨pure,price⟩ := low small
    have product := mul_le_mul_of_nonneg_left pure (mul_nonneg nonneg (sub_nonneg.mpr one))
    have expansion : exteriorBill μ e z total 1 t=t^2*μ+t*(1-t)*e+(1-t)*z+t*total := by
      unfold exteriorBill priceBill;ring
    change target*q≤exteriorBill μ e z total 1 t at price
    rw [expansion] at price
    have nonnegative : 0≤t^2*μ+t*(1-t)*(μ-k*(1-d)^2)+(1-t)*z+t*total-target*q := by
      linarith only [product,price]
    have id : t^2*μ+t*(1-t)*(μ-k*(1-d)^2)+(1-t)*z+t*total-target*q=
        p/(1-d)*(z-(target*d-(total+μ-target-k*p^2)/p*(q-d)+k*(q-d)^2)) := by
      have replace : q=1-p := by linarith
      dsimp [t];rw [replace];field_simp;ring
    rw [id] at nonnegative
    have result := nonneg_of_mul_nonneg_right nonnegative (div_pos p0 den)
    linarith only [result]
  · rw [max_eq_left (by linarith)]
    simp only [mul_zero,sub_zero,zero_pow (by decide : 2≠0),add_zero]
    apply le_of_mul_le_mul_left (a:=q) _ q0
    simpa [mul_assoc,mul_comm,mul_left_comm] using high (le_of_not_ge small)

theorem tail_average {I : Type} [Fintype I] (A : M I) (sy : symm A) (ν c : V I) (hw : capacities ν)
    (q k C target : ℝ)
    (price : ∀ i,target*row A ν i-C*max 0 (q-row A ν i)+k*(max 0 (q-row A ν i))^2≤neighborField A ν c i) :
    let d := row A ν
    let w i := max 0 (q-d i)
    0≤∑ i,ν i*(d i*c i-target*d i+C*w i-k*(w i)^2) := by
  let d := row A ν
  let w i := max 0 (q-d i)
  have pay := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (price i) (hw.1 i))
  rw [neighbor_expectation A sy] at pay
  have move (i : I) : ν i*(d i*c i-target*d i+C*w i-k*(w i)^2)=
      ν i*d i*c i-ν i*(target*d i-C*w i+k*(w i)^2) := by ring
  dsimp only
  change 0≤∑ i,ν i*(d i*c i-target*d i+C*w i-k*(w i)^2)
  simp_rw [move,sum_sub_distrib];exact sub_nonneg.mpr pay

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.priced_tail
#print axioms SparseHalfSuite.Cuts.tail_average
