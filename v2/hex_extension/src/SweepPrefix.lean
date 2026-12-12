import SweepVector
open Finset
namespace SparseHalfSuite.Graphon.Third.Sweep
noncomputable section
set_option maxHeartbeats 1500000
variable {R : Type} [LinearOrder R] [Fintype R]

structure Prefix (u : R→ℝ) : Prop where
  bound : ∀ i, 0≤u i ∧ u i≤1
  order : ∀ i j, i<j→u i=1 ∨ u j=0

variable {u v A B : R→ℝ}

omit [Fintype R] in
theorem pair_order (p : Prefix u) (q : Prefix v) : u≤v ∨ v≤u:=by
  by_contra miss
  obtain ⟨i,hi⟩ : ∃ i,v i<u i:=not_forall.mp (show ¬ ∀ i,u i≤v i from
    fun h=>miss (Or.inl h)) |>.imp fun i h=>lt_of_not_ge h
  obtain ⟨j,hj⟩ : ∃ j,u j<v j:=not_forall.mp (show ¬ ∀ j,v j≤u j from
    fun h=>miss (Or.inr h)) |>.imp fun j h=>lt_of_not_ge h
  rcases lt_trichotomy i j with lo|eq|hi'
  · rcases q.order i j lo with a|a <;> linarith only [a,hi,hj,(p.bound j).1,(p.bound i).2]
  · subst j;exact hi.not_gt hj
  · rcases p.order j i hi' with a|a <;> linarith only [a,hi,hj,(q.bound i).1,(q.bound j).2]

omit [Fintype R] in
theorem prefix_zero : Prefix (0:R→ℝ):=by
  exact ⟨fun _=>⟨le_rfl,zero_le_one⟩,fun _ _ _=>Or.inr rfl⟩

omit [Fintype R] in
theorem prefix_one : Prefix (1:R→ℝ):=by
  exact ⟨fun _=>⟨zero_le_one,le_rfl⟩,fun _ _ _=>Or.inl rfl⟩

omit [Fintype R] in
theorem head_pos (p : Prefix u) (a : ∀ i,0≤A i) (i) : 0≤head A u i:=
  mul_nonneg (a i) (p.bound i).1
omit [Fintype R] in
theorem tail_pos (p : Prefix u) (a : ∀ i,0≤A i) (i) : 0≤tail A u i:=
  mul_nonneg (a i) (sub_nonneg.mpr (p.bound i).2)

omit [LinearOrder R] in
theorem amount_pos (a : ∀ i,0≤A i) : 0≤amount A:=sum_nonneg fun i _=>a i

theorem amount_le (p : Prefix u) (a : ∀ i,0≤A i) : amount (head A u)≤amount A:=by
  apply sum_le_sum
  intro i _
  exact mul_le_of_le_one_right (a i) (p.bound i).2

def stroke (r : R) (x : ℝ) (i : R) : ℝ:=if i<r then 1 else if i=r then x else 0

omit [Fintype R] in
theorem stroke_ok (r : R) (x : ℝ) (ok : 0≤x ∧ x≤1) : Prefix (stroke r x):=by
  constructor
  · intro i
    unfold stroke
    split_ifs <;> first | exact ok | constructor <;> norm_num
  intro i j ij
  by_cases a : i<r
  · exact Or.inl (if_pos a)
  have h:=lt_of_le_of_lt (le_of_not_gt a) ij
  exact Or.inr (by simp [stroke,h.not_gt,h.ne'])

theorem stroke_size (A : R→ℝ) (r : R) (x : ℝ) :
    amount (head A (stroke r x))=(∑ i∈univ.filter (·<r), A i)+A r*x:=by
  rw [amount,sum_filter]
  have add : A r*x=∑ i,if i=r then A i*x else 0:=by simp
  rw [add,←sum_add_distrib]
  refine sum_congr rfl fun i _=>?_
  rcases lt_trichotomy i r with lo|eq|hi
  · simp [head,stroke,lo,lo.ne]
  · subst i;simp [head,stroke]
  · simp [head,stroke,hi.not_gt,hi.ne']

end
end SparseHalfSuite.Graphon.Third.Sweep
#print axioms SparseHalfSuite.Graphon.Third.Sweep.pair_order
#print axioms SparseHalfSuite.Graphon.Third.Sweep.prefix_zero
#print axioms SparseHalfSuite.Graphon.Third.Sweep.prefix_one
#print axioms SparseHalfSuite.Graphon.Third.Sweep.head_pos
#print axioms SparseHalfSuite.Graphon.Third.Sweep.tail_pos
#print axioms SparseHalfSuite.Graphon.Third.Sweep.amount_pos
#print axioms SparseHalfSuite.Graphon.Third.Sweep.amount_le
#print axioms SparseHalfSuite.Graphon.Third.Sweep.stroke_ok
#print axioms SparseHalfSuite.Graphon.Third.Sweep.stroke_size
