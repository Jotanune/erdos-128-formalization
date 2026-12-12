import Curve.Cap
import Curve.Gain
import Erdos128.WeightedMantel

/- Marks may cut a vertex fractionally. The only extra hypothesis on a
mark is its zero energy, obtained for example on a neighbourhood. -/
namespace L128.Curve.Reserve
open Erdos128 Universal Universal.Price Universal.Fill
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w I D Z U : V → ℝ} {u m B : ℝ}

structure Scope (G : SimpleGraph V) (w : V → ℝ) : Prop where
  tf : TriangleFree G
  hw : Normalized w
  ce : NoCheapHalf G w (23/1000)
  hr : density G w ≤ 3197/10000

structure Mark (G : SimpleGraph V) (w I D Z U : V → ℝ) (u m B : ℝ) : Prop where
  split : Split w I D u
  within : Subweight D Z
  zero : energy G Z = 0
  join : ∀ i,Z i+U i=D i
  mdef : 1-2*(∑ i,Z i)=m
  Bdef : m+u=B

theorem mark (G : SimpleGraph V) (h : Split w I D u) (hz : Subweight D Z)
    (he : energy G Z=0) :
    Mark G w I D Z (fun i => D i-Z i) u (1-2*(∑ i,Z i)) (1-2*(∑ i,Z i)+u) :=
  ⟨h,hz,he,fun _ => by ring,rfl,rfl⟩

theorem root_mark (tf : TriangleFree G) (h : Split w I D u) (i : V) :
    let Z := restricted D (neighborSites G i)
    Mark G w I D Z (fun j => D j-Z j) u (1-2*weightedDegree G D i)
      (1-2*weightedDegree G D i+u) := by
  apply mark G h
  · intro j
    by_cases h' : G.Adj i j <;> simp [restricted,neighborSites,h',(h.rest j).1]
  · exact energy_restricted_independent G _ _ (neighborhood_independent G tf i)

theorem split_cross {A X Y : V → ℝ} (G : SimpleGraph V)
    (h : ∀ i,A i+X i=Y i) (J : V → ℝ) :
    interaction G J Y=interaction G J A+interaction G J X := by
  have he : Y = (fun i => A i+1*X i) := by funext i; simpa using (h i).symm
  rw [he,interaction_shift,one_mul]

theorem cross_bounds {A X : V → ℝ} (G : SimpleGraph V)
    (ha : ∀ i, 0 ≤ A i) (hx : ∀ i,0 ≤ X i) :
    0 ≤ interaction G A X ∧ interaction G A X ≤ (∑ i,A i)*(∑ i,X i) := by
  rw [interaction_eq_degree_sum,mul_comm (∑ i,A i),Finset.sum_mul]
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i)
      (Finset.sum_nonneg fun j _ => by split_ifs;exact ha j;exact le_rfl)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => by split_ifs;exact le_rfl;exact ha j) (hx i)

variable (s : Scope G w) (h : Mark G w I D Z U u m B)
include h

theorem Mark.small : Subweight w Z :=
  fun i => ⟨(h.within i).1,(h.within i).2.trans (h.split.rest i).2⟩

theorem Mark.pos (i : V) : 0 ≤ U i := by
  linarith only [h.join i,(h.within i).2]

theorem Mark.below (i : V) : U i ≤ D i := by
  linarith only [h.join i,(h.within i).1]

theorem Mark.mass : ∑ i,U i=B/2 := by
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => h.join i)
  rw [Finset.sum_add_distrib] at e
  linarith only [e,h.split.other,h.mdef,h.Bdef]

theorem Mark.ule : u ≤ 1 := by
  linarith only [h.split.mass,Finset.sum_nonneg (s:=Finset.univ) fun i _ => (h.split.bought i).1]

theorem Mark.paid : density G D = 2*interaction G Z U + density G U := by
  have e : D=(fun i => Z i+1*U i) := by funext i;simpa using (h.join i).symm
  rw [e,density,energy_affine,h.zero,density]
  ring

theorem Mark.cost : 2*interaction G D U=density G D+density G U := by
  rw [interaction_symm,split_cross G h.join,interaction_self,interaction_symm G U Z,h.paid,density]
  ring

theorem Mark.wind : density G w-density G I-density G D=2*interaction G I D := by
  rw [h.split.total]
  unfold density
  ring

theorem Mark.fore :
    2*interaction G w U=density G D+density G U+2*interaction G I U := by
  have e := split_cross G h.split.part U
  rw [interaction_symm G U w,interaction_symm G U D,interaction_symm G U I] at e
  linarith only [e,h.cost]

theorem Mark.back :
    2*interaction G w Z=density G D-density G U+2*interaction G I D-2*interaction G I U := by
  have e := split_cross G h.split.part Z
  rw [interaction_symm G Z w,interaction_symm G Z I,split_cross G h.join Z,
    interaction_self,h.zero] at e
  linarith only [e,h.paid,split_cross G h.join I]

include s

theorem Scope.m_bound : 1/5 < m := by
  linarith only [h.mdef, independent_cap s.hw s.ce s.hr h.small h.zero]

theorem Scope.B_bound (hu : 0 ≤ u) : 0 < B := by
  linarith only [s.m_bound h,hu,h.Bdef]

theorem Scope.mantel : density G U ≤ B^2/8 := by
  have ht := weighted_mantel G s.tf U h.pos
  rw [h.mass] at ht
  unfold density
  linarith only [ht]

/-- Every scalar factor used in the two-field construction. This lemma
is valid on either side of the mass split. -/
theorem Scope.signs :
    let F := density G w-density G I-density G D
    let a := ∑ i,Z i
    let M := ∑ i,D i
    let p := density G D
    let v := density G U
    let C := interaction G I U
    0 ≤ F ∧ 0 ≤ M^2/2-p ∧ 0 ≤ p ∧ 0 ≤ (2/5)*M-p-F/2 ∧ 0 ≤ 2/5-a ∧
    0 ≤ v ∧ 0 ≤ p-v ∧ 0 ≤ B^2/8-v ∧ 0 ≤ a*B-p+v ∧ 0 ≤ C ∧ 0 ≤ F-2*C ∧
    0 ≤ (2/5)*B-p-v-2*C ∧ 0 ≤ 2*(2/5)*a-p+v-F+2*C := by
  dsimp only
  rw [h.wind]
  have hi (j) := (h.split.bought j).1
  have hd (j) := (h.split.rest j).1
  have hz (j) := (h.within j).1
  have hD := integrated_cap s.tf s.hw s.ce s.hr hd
  rw [interaction_symm,split_cross G h.split.part,interaction_symm G D I,interaction_self] at hD
  have he := integrated_cap s.tf s.hw s.ce s.hr h.pos
  rw [h.mass] at he
  have hc := (cross_bounds G hz h.pos).2
  rw [h.mass] at hc
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact mul_nonneg (by norm_num) (cross_bounds G hi hd).1
  · unfold density;linarith only [weighted_mantel G s.tf D hd]
  · exact mul_nonneg (by norm_num) (energy_nonneg _ hd)
  · unfold density;linarith only [hD]
  · exact sub_nonneg.mpr (independent_cap s.hw s.ce s.hr h.small h.zero).le
  · exact mul_nonneg (by norm_num) (energy_nonneg _ h.pos)
  · linarith only [h.paid,(cross_bounds G hz h.pos).1]
  · exact sub_nonneg.mpr (s.mantel h)
  · linarith only [h.paid,hc]
  · exact (cross_bounds G hi h.pos).1
  · linarith only [split_cross G h.join I,(cross_bounds G hi hz).1]
  · linarith only [he,h.fore]
  · linarith only [integrated_cap s.tf s.hw s.ce s.hr hz,h.back]

end
end L128.Curve.Reserve
#print axioms L128.Curve.Reserve.Scope.signs
