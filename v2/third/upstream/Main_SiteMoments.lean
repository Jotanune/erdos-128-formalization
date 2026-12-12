import Main_SiteConstraints
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

def neighborField (A : M I) (ν f : V I) (i : I) := ∑ j,neighborMass A ν i j*f j

theorem neighbor_expectation (A : M I) (sy : symm A) (ν f : V I) :
    (∑ i,ν i*neighborField A ν f i)=∑ j,ν j*row A ν j*f j := by
  unfold neighborField neighborMass row
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro i _
  rw [sy i j];ring

omit [Fintype I] in
theorem neighbors_disjoint (A : M I) (tf : R4Sphere.TF A) {u v : I} (edge : A u v=1) (j : I) :
    A u j+A v j≤1 := by
  have tri := tf.triangle u v j;rw [tf.symmetry j u,edge] at tri
  rcases tf.entries u j with a|a <;> rcases tf.entries v j with b|b <;> rw [a,b] at tri ⊢ <;> norm_num at *

theorem price_cap (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (x0 : ∀ i,0≤X i)
    (law : capacities ν) {y : ℝ} (yp : 0<y) (u : I) :
    let c i := row A X i/y
    neighborField A ν c u≤row A ν u*((∑ j,X j)/y-c u) := by
  let c i := row A X i/y
  have prices {i} (edge : A u i=1) : c i+c u≤(∑ j,X j)/y := by
    have d := sum_le_sum (s:=univ) (fun j _=>mul_le_mul_of_nonneg_right (neighbors_disjoint A tf edge j) (x0 j))
    simp only [add_mul,sum_add_distrib,one_mul] at d
    unfold c;rw [←add_div];apply div_le_div_of_nonneg_right _ yp.le
    change row A X u+row A X i≤∑ j,X j at d;linarith
  change (∑ j,neighborMass A ν u j*c j)≤(∑ j,A u j*ν j)*_
  rw [sum_mul]
  apply sum_le_sum;intro j _
  rcases tf.entries u j with z|one
  · simp [neighborMass,z]
  · simp only [neighborMass,one,one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [prices one]) (law.1 j)

theorem tail_ceiling {d p q k μ e s : ℝ} (pq : p+q=1) (sq : s*q=μ-k*p^2)
    (q0 : 0<q) (low : d≤q → e≤μ-k*(1-d)^2) (high : q≤d → e≤d*(μ-k*p^2)/q) :
    let w := max 0 (q-d)
    e≤s*d+(s-2*k*p)*w-k*w^2 := by
  dsimp only
  by_cases small : d≤q
  · rw [max_eq_right (by linarith)]
    have id : μ-k*(1-d)^2=s*d+(s-2*k*p)*(q-d)-k*(q-d)^2 := by
      rw [show 1-d=p+(q-d) by linarith];linear_combination -sq
    exact (low small).trans_eq id
  · rw [max_eq_left (by linarith)];simp only [mul_zero,add_zero,zero_pow (by decide : 2≠0),sub_zero]
    have h := high (le_of_not_ge small)
    apply h.trans_eq
    rw [←sq];field_simp;ring

theorem averaged_variance (A : M I) (sy : symm A) (ν : V I) (law : capacities ν)
    (p q k μ s : ℝ) (pq : p+q=1) (coef : s*q=μ-k*p^2) (q0 : 0<q)
    (low : ∀ i,row A ν i≤q → form A (neighborMass A ν i) ν≤μ-k*(1-row A ν i)^2)
    (high : ∀ i,q≤row A ν i → form A (neighborMass A ν i) ν≤row A ν i*(μ-k*p^2)/q) :
    let d := row A ν
    let r := ∑ i,ν i*d i
    let w i := max 0 (q-d i)
    (∑ i,ν i*(d i-r)^2)≤r*(s-r)+∑ i,ν i*((s-2*k*p)*w i-k*(w i)^2) := by
  let d := row A ν
  let r := ∑ i,ν i*d i
  let w i := max 0 (q-d i)
  let H i := (s-2*k*p)*w i-k*(w i)^2
  have bound i : neighborField A ν d i≤s*d i+H i := by
    have t := tail_ceiling pq coef q0 (low i) (high i)
    change form A (neighborMass A ν i) ν≤_ at t
    change form A (neighborMass A ν i) ν≤_
    linarith only [t]
  have budget := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (bound i) (law.1 i))
  rw [neighbor_expectation A sy] at budget
  have part (i : I) : ν i*(s*d i+H i)=s*(ν i*d i)+ν i*H i := by ring
  simp_rw [part] at budget
  rw [sum_add_distrib,←mul_sum] at budget
  have expand (i : I) : ν i*(d i-r)^2=ν i*d i*d i-(2*r)*(ν i*d i)+r^2*ν i := by ring
  change (∑ i,ν i*(d i-r)^2)≤r*(s-r)+∑ i,ν i*H i
  simp only [expand,sum_add_distrib,sum_sub_distrib,←mul_sum,law.2,mul_one]
  change (∑ i,ν i*d i*d i)≤s*r+∑ i,ν i*H i at budget
  change (∑ i,ν i*d i*d i)-2*r*r+r^2≤r*(s-r)+∑ i,ν i*H i
  linarith only [budget]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.neighbor_expectation
#print axioms SparseHalfSuite.Cuts.neighbors_disjoint
#print axioms SparseHalfSuite.Cuts.price_cap
#print axioms SparseHalfSuite.Cuts.tail_ceiling
#print axioms SparseHalfSuite.Cuts.averaged_variance
