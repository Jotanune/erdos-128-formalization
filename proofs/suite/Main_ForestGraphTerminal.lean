import Main_ForestGraphCoordinates
import Main_ForestDualGrid
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

/-- Joint dual leaves are consumed directly on a minimum cut of the
original graph. Its four recorded coordinates determine the inputs of
the scalar leaf; all probabilities, costs and degree caps are derived. -/
theorem graph_joint_leaf (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) (positive : ∀ i,0<w i) (S : Finset I)
    (minimum : ∀ U,insideCost (matrixOf E) w S ≤ insideCost (matrixOf E) w U)
    {x y T : ℝ} (xp : 0<x) (yp : 1/2<y) (total : x+y=1) (floor : 4899/200000≤T)
    (mx : ∑ i,shore w S i=x) (my : ∑ i,shore w Sᶜ i=y) :
    let A := matrixOf E
    JointGridCover x y T (2*energy A (shore w Sᶜ)/y^2) (energy A (shore w S))
      ((energy A w-insideCost A w S)/(x*y)) (energy A w) → beta A w<T := by
  intro A cover
  let U := {i : I // i∈S}
  let Z := {i : I // i∉S}
  let e := Equiv.sumCompl (fun i=>i∈S)
  let P (i j : U) := decide (E i.val j.val)
  let Q (i j : Z) := decide (E i.val j.val)
  let R (i : U) (j : Z) := decide (E i.val j.val)
  let π (i : U) := w i.val/x
  let ν (j : Z) := w j.val/y
  let B := blockGraph (fun i j=>bit (P i j)) (fun i j=>bit (Q i j)) (fun i j=>bit (R i j))
  let v := mixedMass x y π ν
  let F : Finset (U⊕Z) := firstShore
  have y0 : 0<y := by linarith
  obtain ⟨prob,law,mass⟩:=cut_block_weights w hw S xp y0 mx my
  have adj : B=(fun i j=>A (e i) (e j)) := cut_block_matrix S sy
  change v=w ∘ e at mass
  have graph := Deletion.matrix_triangle E sy ir tf
  have block : R4Sphere.TF B := by rw [adj];exact
    ⟨fun i j=>graph.symmetry _ _,fun i j=>graph.entries _ _,fun i=>graph.diagonal _,fun i j k=>graph.triangle _ _ _⟩
  have cost : energy B v=energy A w := by rw [adj,mass,relabel_energy]
  have opt : beta B v=beta A w := by rw [adj,mass,relabel_beta e A hw]
  obtain ⟨best,value,_⟩:=physical_relabel_cut A w S minimum
  rw [←adj,←mass] at best value
  have first : shore v F=(shore w S) ∘ e := by
    funext j;rw [mass];cases j with
    | inl a => change (if Sum.inl a∈F then w a.val else 0)=shore w S a.val;simp [F,firstShore,shore,a.property]
    | inr b => change (if Sum.inr b∈F then w b.val else 0)=shore w S b.val;simp [F,firstShore,shore,b.property]
  have second : shore v Fᶜ=(shore w Sᶜ) ∘ e := by
    funext j;rw [mass];cases j with
    | inl a => change (if Sum.inl a∈Fᶜ then w a.val else 0)=shore w Sᶜ a.val;simp [F,firstShore,shore,a.property]
    | inr b => change (if Sum.inr b∈Fᶜ then w b.val else 0)=shore w Sᶜ b.val;simp [F,firstShore,shore,b.property]
  have eX : energy B (shore v F)=energy A (shore w S) := by rw [first,adj,relabel_energy]
  have eY : energy B (shore v Fᶜ)=energy A (shore w Sᶜ) := by rw [second,adj,relabel_energy]
  obtain ⟨r,a,L⟩:=physical_forest_coordinates (fun i j=>bit (P i j)) (fun i j=>bit (Q i j)) R π ν prob law xp y0 total block.symmetry
  change _=2*energy B (shore v Fᶜ)/y^2 at r
  change _=energy B (shore v F) at a
  change _=(energy B v-insideCost B v F)/(x*y) at L
  rw [eY] at r;rw [eX] at a;rw [cost,value] at L
  have ps (i j : U) : P i j=P j i := by
    by_cases h : E i.val j.val
    · simp [P,h,sy h]
    · simp [P,h,show ¬E j.val i.val from fun k=>h (sy k)]
  have qs (i j : Z) : Q i j=Q j i := by
    by_cases h : E i.val j.val
    · simp [Q,h,sy h]
    · simp [Q,h,show ¬E j.val i.val from fun k=>h (sy k)]
  have small (i j : U) (ij : P i j=true) (b : Z) : ¬(R i b=true ∧ R j b=true) := by
    rintro ⟨ib,jb⟩;exact tf i.val j.val b.val (of_decide_eq_true ij) (of_decide_eq_true jb) (sy (of_decide_eq_true ib))
  have large (i j : Z) (ij : Q i j=true) (b : U) : ¬(R b i=true ∧ R b j=true) := by
    rintro ⟨bi,bj⟩;exact tf b.val i.val j.val (of_decide_eq_true bi) (of_decide_eq_true ij) (sy (of_decide_eq_true bj))
  rw [←opt];apply joint_grid_for_cut P Q R ps qs π ν prob law (fun j=>div_pos (positive _) y0)
    small large xp yp total floor block best
  rw [r,a,L];change JointGridCover _ _ _ _ _ _ (energy B v)
  rw [cost];exact cover

theorem graph_dual_leaf (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) (positive : ∀ i,0<w i) (S : Finset I)
    (minimum : ∀ U,insideCost (matrixOf E) w S ≤ insideCost (matrixOf E) w U)
    {x y T : ℝ} (xp : 0<x) (yp : 1/2<y) (total : x+y=1) (floor : 4899/200000≤T)
    (mx : ∑ i,shore w S i=x) (my : ∑ i,shore w Sᶜ i=y) :
    let A := matrixOf E
    DualGridCover x y T (2*energy A (shore w Sᶜ)/y^2) (energy A (shore w S))
      ((energy A w-insideCost A w S)/(x*y)) (energy A w) → beta A w<T := by
  intro A cover;apply graph_joint_leaf sy ir tf hw positive S minimum xp yp total floor mx my
  exact scalar_grid_mono (fun _ _ h=>Or.inl h) cover

theorem graph_direct_leaf (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) (positive : ∀ i,0<w i) (S : Finset I)
    (minimum : ∀ U,insideCost (matrixOf E) w S ≤ insideCost (matrixOf E) w U)
    {x y T : ℝ} (xp : 0<x) (yp : 1/2<y) (total : x+y=1) (floor : 4899/200000≤T)
    (mx : ∑ i,shore w S i=x) (my : ∑ i,shore w Sᶜ i=y) :
    let A := matrixOf E
    DirectGridCover x y T (2*energy A (shore w Sᶜ)/y^2) (energy A (shore w S))
      ((energy A w-insideCost A w S)/(x*y)) (energy A w) → beta A w<T := by
  intro A cover;apply graph_joint_leaf sy ir tf hw positive S minimum xp yp total floor mx my
  exact scalar_grid_mono (fun _ _ h=>Or.inr h) cover
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.graph_joint_leaf
#print axioms SparseHalfSuite.Cuts.graph_dual_leaf
#print axioms SparseHalfSuite.Cuts.graph_direct_leaf
