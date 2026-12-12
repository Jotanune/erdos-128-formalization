import PetersenCurve.Graph

namespace L128.PetersenCurve.Examples
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

def office (f : Label n → ℝ) (x : Fin 4) := f (.inl x)
def above (f : Label n → ℝ) (i : Fin 3) (u : Fin n) := f (.inr (i,.inl u))
def below (f : Label n → ℝ) (i : Fin 3) (u : Fin n) := f (.inr (i,.inr u))
def north (f : Label n → ℝ) (i : Fin 3) := ∑ u, above f i u
def south (f : Label n → ℝ) (i : Fin 3) := ∑ u, below f i u
def load (f : Label n → ℝ) (i : Fin 3) := north f i + south f i
def expense (b : ℕ) (f : Label n → ℝ) (i : Fin 3) :=
  direct (office f) i * north f i + reverse (office f) i * south f i +
    link b (above f i) (below f i)

theorem mass (f : Label n → ℝ) :
    (∑ v,f v) = (∑ i,office f i) + ∑ j,load f j := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,office,load,north,south,above,below]

theorem outside (f : Label n → ℝ) :
    (∑ x : Fin 4,∑ v : Site n,if sees x v.1 v.2 then office f x * f (.inr v) else 0)
     = ∑ i,(direct (office f) i * north f i + reverse (office f) i * south f i) := by
  rw [sum_comm,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _=>?_
  rw [Fintype.sum_sum_type]
  have A (u : Fin n) (x : Fin 4) :
      (if sees x i (.inl u) then office f x * f (.inr (i,.inl u)) else 0) =
      (if bit x i then office f x else 0) * above f i u := by
    by_cases h : bit x i <;> simp [h,sees,above]
  have B (u : Fin n) (x : Fin 4) :
      (if sees x i (.inr u) then office f x * f (.inr (i,.inr u)) else 0) =
      (if bit x i then 0 else office f x) * below f i u := by
    by_cases h : bit x i <;> simp [h,sees,below]
  simp only [A,B,←sum_mul,←mul_sum,direct,reverse,north,south]

theorem vertical (b : ℕ) (f : Label n → ℝ) (i : Fin 3) :
    (∑ x : Wing n,∑ y : Wing n,
      if joined b x y then f (.inr (i,x))*f (.inr (i,y)) else 0)
        = 2*link b (above f i) (below f i) := by
  have E : (∑ y,∑ x, if shift b x y then below f i y * above f i x else 0) =
      link b (above f i) (below f i) := by
    rw [sum_comm]
    unfold link
    exact sum_congr rfl fun x _=>sum_congr rfl fun y _=>by rw [mul_comm]
  change (∑ x : Wing n,∑ y : Wing n,
    if joined b x y then f (.inr (i,x))*f (.inr (i,y)) else 0) = _
  simp only [Fintype.sum_sum_type,joined,if_false,sum_const_zero,add_zero,zero_add]
  change link b (above f i) (below f i) +
    (∑ y,∑ x, if shift b x y then below f i y * above f i x else 0) = _
  rw [E,two_mul]

theorem inside (b : ℕ) (f : Label n → ℝ) :
    (∑ u : Site n,∑ v : Site n,if paired b u v then f (.inr u) * f (.inr v) else 0) =
      ∑ i,2*link b (above f i) (below f i) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _=>?_
  rw [←vertical]
  refine sum_congr rfl fun x _=>?_
  rw [Fintype.sum_prod_type]
  refine (sum_eq_single i ?_ ?_).trans ?_
  · intro j _ hj
    exact sum_eq_zero fun y _ => by simp [paired,Ne.symm hj]
  · simp
  · simp [paired]

theorem total (b : ℕ) (f : Label n → ℝ) :
    energy (graph n b) f=∑ i,expense b f i := by
  have S :
      (∑ v : Site n, ∑ x : Fin 4, if sees x v.1 v.2 then f (.inr v)*office f x else 0) =
      (∑ x : Fin 4, ∑ v : Site n, if sees x v.1 v.2 then office f x*f (.inr v) else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _=>sum_congr rfl fun v _=>by rw [mul_comm]
  unfold energy
  simp only [Fintype.sum_sum_type,sum_add_distrib,graph,edges,if_false,sum_const_zero,zero_add]
  unfold office at S
  rw [S,inside]
  have H := outside f
  unfold office at H
  rw [H]
  unfold expense office
  simp only [sum_add_distrib,←mul_sum]
  ring

end
end L128.PetersenCurve.Examples
#print axioms L128.PetersenCurve.Examples.total

