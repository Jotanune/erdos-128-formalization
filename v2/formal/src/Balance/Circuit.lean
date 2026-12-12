import Balance.Pivot

namespace L128.Balance
open Erdos128 L128.Universal L128.Universal.Fill Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {V R : Type*} [Fintype V] [Fintype R] {G : SimpleGraph V}
   {b : ℝ} {M D : R → V → ℝ} {n : ℕ}

def shift (i j k : V) : ℝ := (if k=i then 1 else 0)-(if k=j then 1 else 0)

omit [Fintype V] in
theorem loop_shift (i : V) : shift i i = fun _=>0 := funext fun _=>sub_self _

theorem shift_energy (G : SimpleGraph V) (x y : V) : energy G (shift x y) ≤ 0 := by
  unfold energy
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  apply sum_nonpos
  intro i _
  apply sum_nonpos
  intro j _
  split_ifs with he
  · have hn := he.ne
    unfold shift
    split_ifs <;> norm_num <;> exact (hn (by subst_vars; rfl)).elim
  · exact le_rfl

structure Circuit (M : R → V → ℝ) (a b c : R) (x y z : V) : Prop where
  diff : a ≠ b
  next : x ≠ z
  prev : x ≠ y
  first : 0 < M a x ∧ 0 < M a z
  second : 0 < M b y ∧ 0 < M b x
  last : y=z ∨ (c≠a ∧ c≠b ∧ 0 < M c z ∧ 0 < M c y)

variable {a e c : R} {x y z : V}

omit [Fintype R] [Fintype V] in
theorem Circuit.reverse (h : Circuit M a e c x y z) : Circuit M e a c x z y := by
  refine ⟨h.diff.symm,h.prev,h.next,h.second.symm,h.first.symm,?_⟩
  rcases h.last with hy|⟨ca,cb,hz,hy⟩
  · exact Or.inl hy.symm
  · exact Or.inr ⟨cb,ca,hy,hz⟩

def path (a b c : R) (x y z : V) (r : R) (i : V) : ℝ :=
  (if r=a then shift z x i else 0)+(if r=b then shift x y i else 0)+
  (if r=c then shift y z i else 0)

omit [Fintype R] [Fintype V] in
theorem path_opposite (a b c : R) (x y z : V) (r : R) :
    path b a c x z y r = fun i => (-1:ℝ)*path a b c x y z r i := by
  funext i
  unfold path shift
  split_ifs <;> ring

omit [Fintype R] [Fintype V] in
theorem Circuit.section_at (h : Circuit M a e c x y z) (r : R) :
    path a e c x y z r = (fun _=>0) ∨ ∃ i j, path a e c x y z r = shift i j ∧
      0 < M r i ∧ 0 < M r j := by
  have third (k : V) (g : r≠c ∨ y=z) : (if r=c then shift y z k else 0) = 0 := by
    rcases g with h'|h'
    · simp [h']
    · simp [h',loop_shift]
  by_cases ha : r=a
  · right
    subst r
    have hc : a≠c ∨ y=z := by
      rcases h.last with hz|hh
      · exact Or.inr hz
      · exact Or.inl hh.1.symm
    refine ⟨z,x,?_,h.first.symm⟩
    funext k
    simp only [path,if_true,h.diff,if_false,third k hc,add_zero]
  by_cases he : r=e
  · right
    subst r
    have hc : e≠c ∨ y=z := by
      rcases h.last with hz|hh
      · exact Or.inr hz
      · exact Or.inl hh.2.1.symm
    refine ⟨x,y,?_,h.second.symm⟩
    funext k
    simp only [path,if_true,ha,if_false,third k hc,zero_add,add_zero]
  by_cases hc : r=c
  · subst r
    rcases h.last with hz|⟨_,_,u,v⟩
    · left;funext i;simp [path,ha,he,hz,loop_shift]
    · right;refine ⟨y,z,?_,v,u⟩;funext i;simp [path,ha,he]
  left;funext i;simp [path,ha,he,hc]

theorem Circuit.move (h : Circuit M a e c x y z) :
    Direction M (path a e c x y z) := by
  constructor
  · refine ⟨a,x,?_⟩
    rcases h.last with hz|⟨ca,_,_,_⟩
    · subst y;simp [path,h.diff,loop_shift,shift,h.next]
    · simp [path,h.diff,ca.symm,shift,h.next]
  · intro r i hn
    rcases h.section_at r with he|⟨v,u,he,hv,hu⟩
    · exact (hn (by rw [he])).elim
    by_cases h₁ : i=v
    · rwa [h₁]
    by_cases h₂ : i=u
    · rwa [h₂]
    exact (hn (by simp [he,shift,h₁,h₂])).elim
  · intro r i hn
    rcases h.section_at r with he|⟨v,u,he,_⟩
    · simp [he] at hn
    rw [he,shift] at hn ⊢
    split_ifs at hn ⊢ <;> norm_num at hn ⊢
  · intro i
    simp only [path,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
    unfold shift;ring
  · intro r
    rcases h.section_at r with he|⟨v,u,he,_⟩
    · simp [he]
    simp [he,shift,sum_sub_distrib]

omit [Fintype R] in
theorem Circuit.nonpos (h : Circuit M a e c x y z) (G : SimpleGraph V) (r : R) :
    energy G (path a e c x y z r) ≤ 0 := by
  rcases h.section_at r with he|⟨v,u,he,_⟩
  · rw [he];simp [energy]
  rw [he];exact shift_energy G v u

theorem shorten (p : Plan G n b M) (h : Circuit M a e c x y z) :
    ∃ W : R → V → ℝ, Plan G n b W ∧ (sites W).card < (sites M).card := by
  rcases le_total (∑ r, interaction G (M r) (path a e c x y z r)) 0 with l|l
  · exact drop p h.move (h.nonpos G) l
  apply drop p h.reverse.move (h.reverse.nonpos G)
  simp only [path_opposite a e c x y z,interaction_scale,←mul_sum]
  linarith only [l]

end
end L128.Balance
#print axioms L128.Balance.shorten
