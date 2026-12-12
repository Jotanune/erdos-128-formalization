import Inertia_TransportMinimum
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def changeColumn (j k t : J) (e : ℝ) := (if t=k then e else 0)-(if t=j then e else 0)
def move (u : I×J→ℝ) (i : I) (j k : J) (e : ℝ) (z : I×J) :=
  u z+(if z.1=i then changeColumn j k z.2 e else 0)

omit [Fintype I] in
theorem move_feasible (E : I→J→Prop) (a : V I) {u : I×J→ℝ} (plan : u∈Plans E a)
    (i : I) (j k : J) (diff : j≠k) (allowed : E i k) {e : ℝ} (pos : 0≤e) (room : e≤u (i,j)) :
    move u i j k e∈Plans E a := by
  apply plan_of_rows
  · rintro ⟨r,t⟩
    by_cases h : r=i
    · subst r;by_cases s : t=j
      · subst t;simp [move,changeColumn,diff];linarith
      · by_cases eq : t=k
        · subst t;simp [move,changeColumn,diff.symm];linarith only [(plan.1 (i,k)).1,pos]
        · simpa [move,changeColumn,s,eq] using (plan.1 (i,t)).1
    · simpa [move,h] using (plan.1 (r,t)).1
  · intro r;by_cases h : r=i
    · subst r;simp [move,changeColumn,sum_add_distrib,sum_sub_distrib,plan.2.1]
    · simpa [move,h] using plan.2.1 r
  · rintro ⟨r,t⟩ no
    have old:=plan.2.2 (r,t) no
    by_cases h : r=i
    · subst r;have nk : t≠k := fun eq=>no (eq ▸ allowed)
      by_cases source : t=j
      · subst t;rw [old] at room;have zeros:=le_antisymm room pos;simp [move,changeColumn,old,zeros]
      · simp [move,changeColumn,nk,source,old]
    · simp [move,old,h]

omit [Fintype J] in
theorem move_incoming (u : I×J→ℝ) (i : I) (j k t : J) (e : ℝ) :
    incoming (move u i j k e) t=incoming u t+changeColumn j k t e := by
  simp [incoming,move,sum_add_distrib]

theorem loss_change (u : I×J→ℝ) (b : V J) (i : I) (j k : J) (diff : j≠k) (e : ℝ) :
    loss b (move u i j k e)=loss b u+2*e*(e-((b k-incoming u k)-(b j-incoming u j))) := by
  let p t:=b t-incoming u t
  have item t : (b t-incoming (move u i j k e) t)^2=(p t)^2+
      (if t=k then e^2-2*e*p k else 0)+(if t=j then e^2+2*e*p j else 0) := by
    rw [move_incoming];by_cases a : t=k
    · subst t;simp [changeColumn,diff.symm,p];ring
    · by_cases s : t=j
      · subst t;simp [changeColumn,diff,p];ring
      · simp [changeColumn,a,s,p]
  unfold loss;simp only [item,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  dsimp [p];ring

theorem maximal_deficit (E : I→J→Prop) (a : V I) (b : V J) {u : I×J→ℝ} (plan : u∈Plans E a)
    (optimal : ∀ v∈Plans E a,loss b u≤loss b v) (i : I) (j k : J) (positive : 0<u (i,j)) (edge : E i k) :
    b k-incoming u k≤b j-incoming u j := by
  by_contra! lower
  have diff : j≠k := fun eq=>by subst k;exact (lt_irrefl _) lower
  let e:=min (u (i,j)) (((b k-incoming u k)-(b j-incoming u j))/2)
  have ep : 0<e := lt_min positive (by linarith)
  have h:=optimal _ (move_feasible E a plan i j k diff edge ep.le (min_le_left _ _))
  rw [loss_change _ _ _ _ _ diff] at h
  have step:=min_le_right (u (i,j)) (((b k-incoming u k)-(b j-incoming u j))/2)
  change e≤_ at step
  have neg:=mul_neg_of_pos_of_neg ep (show e-((b k-incoming u k)-(b j-incoming u j))<0 by linarith only [lower,step])
  linarith only [h,neg]
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.move_feasible
#print axioms SparseHalfSuite.Transport.move_incoming
#print axioms SparseHalfSuite.Transport.loss_change
#print axioms SparseHalfSuite.Transport.maximal_deficit

