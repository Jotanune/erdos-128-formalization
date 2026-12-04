import Main_ForestDualTerminal
import Main_ForestDirectTest
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows
noncomputable section

def markedAmounts (x y T r a L P J H D Dx : ℝ) : CutAmounts :=
  ⟨x,y,r,T,a+y^2*r/2,a,L,P,D,Dx,J,H,3673/10000⟩

/-- This leaf predicate contains only real coordinates and interval
inequalities. All appearances of the graph are confined to its consumer. -/
def ScalarGridCover (checks : CutAmounts→ℝ→Prop) (x y T r a L P : ℝ) : Prop :=
  ∃ J H D Dx cap : ℝ,
  let z := markedAmounts x y T r a L P J H D Dx
  z.i≤cap ∧ (z.α/2)/y≤D ∧ z.α/2≤Dx ∧ 0<z.s ∧ 6*J<r ∧ 2*J<D ∧
  checks z cap ∧ DegreeGrid z

def DirectBounds (z : CutAmounts) (cap : ℝ) : Prop :=
  ∀ n,DirectRange z n → z.directJ cap n≤z.J ∧ z.directB cap n z.J≤z.r*z.H

abbrev DualGridCover := ScalarGridCover DualBounds
abbrev DirectGridCover := ScalarGridCover DirectBounds
abbrev JointGridCover := ScalarGridCover (fun z c=>DualBounds z c ∨ DirectBounds z c)

theorem scalar_grid_mono {f g : CutAmounts→ℝ→Prop} (h : ∀ z c,f z c → g z c)
    {x y T r a L P : ℝ} (cover : ScalarGridCover f x y T r a L P) : ScalarGridCover g x y T r a L P := by
  obtain ⟨J,H,D,Dx,c,cost,dY,dX,sp,sep,room,rows,grid⟩:=cover
  exact ⟨J,H,D,Dx,c,cost,dY,dX,sp,sep,room,h _ _ rows,grid⟩

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem joint_grid_for_cut (P : X→X→Bool) (Q : Y→Y→Bool) (R : X→Y→Bool)
    (ps : ∀ i j,P i j=P j i) (qs : ∀ i j,Q i j=Q j i) (π : V X) (ν : V Y)
    (p : capacities π) (v : capacities ν) (positive : ∀ i,0<ν i)
    (small : ∀ i j,P i j=true → ∀ u,¬(R i u=true ∧ R j u=true))
    (large : ∀ i j,Q i j=true → ∀ a,¬(R a i=true ∧ R a j=true))
    {x y T : ℝ} (xp : 0<x) (yp : 1/2<y) (total : x+y=1) (floor : 4899/200000≤T) :
    let Gx i j := bit (P i j)
    let G i j := bit (Q i j)
    let A := blockGraph Gx G (fun a i=>bit (R a i))
    let w := mixedMass x y π ν
    R4Sphere.TF A → (∀ U,insideCost A w firstShore ≤ insideCost A w U) →
    JointGridCover x y T (pairSum ν G) (x^2*pairSum π Gx/2)
      (average π (fun a=>average ν (fun i=>bit (R a i)))) (energy A w) → beta A w<T := by
  classical
  intro Gx G A w tf minimum cover
  obtain ⟨J,H,D,Dx,cap,cheap,dY,dX,sp,sep,room,rows,grid⟩:=cover
  let z := markedAmounts x y T (pairSum ν G) (x^2*pairSum π Gx/2) (average π (fun a=>average ν (fun i=>bit (R a i)))) (energy A w) J H D Dx
  have inside : insideCost A w firstShore=z.i := first_shore_cost Gx G (fun a i=>bit (R a i)) π ν x y
  by_contra! bad
  let E i j := A i j=1
  obtain ⟨sy,ir,tri,AId⟩:=boolean_adjacency A tf
  change matrixOf E=A at AId
  have y0 : 0<y := by linarith
  have t0 : 0<T := by linarith only [floor]
  have hw := mixed_probability π ν p v xp.le y0.le total
  have deg : ∀ j,row A w j≤3673/10000 := by
    intro j
    have d := forest_degree_cap (E:=E) sy ir tri hw t0 (by norm_num : (1:ℝ)/3≤3673/10000)
      (forest_alpha_endpoint floor) (by rw [AId];exact bad) j
    rw [AId] at d;exact d.le
  obtain ⟨left,right,ind⟩:=minimum_block_caps Gx G R π ν p xp y0 tf minimum deg
  let W j := average π (fun i=>bit (R i j))
  let jval := average ν (fun i=>row G ν i*(1/2-W i))
  let bval := average ν (fun i=>row G ν i*|2*W i-1|)
  have paid : jval≤z.J ∧ bval≤z.r*z.H := by
    rcases rows with dual|direct
    · exact dual_block_observables Gx G R π ν p v z cap xp yp total floor rfl rfl dual tf minimum
        (inside.trans_le cheap) bad
    · obtain ⟨n,ok,jbound,bbound⟩:=direct_block_witness Gx G R π ν p v z cap xp yp total t0
          rfl rfl (fun i hi=>(right i hi).trans dY) tf (inside.trans_le cheap) bad
      obtain ⟨jj,bb⟩:=direct n ok
      have jmax : jval≤z.J := jbound.trans jj
      have bmax : z.directB cap n jval≤z.directB cap n z.J := by unfold CutAmounts.directB;linarith only [jmax]
      exact ⟨jmax,bbound.trans (bmax.trans bb)⟩
  have finish := moment_terminal P Q R ps qs π ν p v positive small large z xp yp total t0 sp
    ((by norm_num : (0:ℝ)≤(3673/10000)/2).trans dX) (by norm_num [z,markedAmounts]) sep room grid
    tf rfl rfl rfl rfl (fun U=>inside.symm.trans_le (minimum U))
    (fun i hi=>(left i hi).trans dX) (fun i=>(right i (positive i)).trans dY)
    (fun i _=>ind i) paid.1 paid.2
  exact bad.not_gt finish
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.scalar_grid_mono
#print axioms SparseHalfSuite.Cuts.joint_grid_for_cut
