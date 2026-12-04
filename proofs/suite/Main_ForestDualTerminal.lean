import Main_ForestBlockObservables
import Main_ForestCutParts
import Main_ForestBlockCaps
import Main_ForestMomentTerminal
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows
noncomputable section

/-- Dual data checked on real scalar coordinates. The price endpoint may
exceed the actual minimum cut cost throughout the enclosing box. -/
def DualBounds (z : CutAmounts) (cap : ℝ) : Prop :=
  let p := 1/(2*z.y)
  let μ := z.r/2
  let k := 4*z.t
  let q := 1-p
  let h := z.x/z.y
  let s := (μ-k*p^2)/q
  let t := ((z.t-cap+z.y^2*μ)/z.y^2)/q
  let C := (h*z.L+μ-t-k*p^2)/p
  ∃ (a b : ForestRow) (U V : ℝ),
    a.majorant (fun d W=>-(d-z.r)*(W-z.L)) z.r z.L q k p s h t C ((3673/10000)/z.y) U ∧
    b.majorant (fun d W=>d*|2*W-1|) z.r z.L q k p s h t C ((3673/10000)/z.y) V ∧
    z.r*(1/2-z.L)+U+a.B*(z.r*(s-z.r))+a.K*μ≤z.J ∧
    V+b.B*(z.r*(s-z.r))+b.K*μ≤z.r*z.H

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem dual_block_observables (P : M X) (G : M Y) (R : X→Y→Bool) (π : V X) (ν : V Y)
    (p : capacities π) (v : capacities ν) (z : CutAmounts) (cap : ℝ)
    (xp : 0<z.x) (yp : 1/2<z.y) (total : z.x+z.y=1) (floor : 4899/200000≤z.t)
    (rId : pairSum ν G=z.r) (LId : average π (fun i=>average ν (fun j=>bit (R i j)))=z.L)
    (dual : DualBounds z cap) :
    let A := blockGraph P G (fun a i=>bit (R a i))
    let w := mixedMass z.x z.y π ν
    R4Sphere.TF A → (∀ U,insideCost A w firstShore ≤ insideCost A w U) →
    insideCost A w firstShore≤cap → z.t≤beta A w →
    let W j := average π (fun i=>bit (R i j))
    average ν (fun i=>row G ν i*(1/2-W i))≤z.J ∧
    average ν (fun i=>row G ν i*|2*W i-1|)≤z.r*z.H := by
  classical
  intro A w tf minimum cheap bad W
  let E i j := A i j=1
  obtain ⟨sy,ir,tri,AId⟩:=boolean_adjacency A tf
  change matrixOf E=A at AId
  have yp0 : 0<z.y := by linarith
  obtain ⟨mx,my,mu,energyY,r,L,read⟩:=normalized_first_fields P G R π ν p v xp yp0
  rw [rId] at mu energyY r
  rw [LId] at L
  obtain ⟨a,b,U,V,hJ,hB,J,B⟩:=dual
  have transfer := two_forest_observables (E:=E) (cap:=cap) sy ir tri
    (mixed_probability π ν p v xp.le yp0.le total) firstShore (by rw [AId];exact minimum) xp yp mx my total floor
    (by rw [AId];exact cheap) (by rw [AId];exact bad) a b U V
  dsimp only at transfer
  rw [AId] at transfer
  rw [r,L,mu,energyY] at transfer
  obtain ⟨first,second⟩:=transfer hJ hB
  exact ⟨(read (fun d W=>d*(1/2-W))).symm.trans_le (first.trans J),
    (read (fun d W=>d*|2*W-1|)).symm.trans_le (second.trans B)⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.dual_block_observables
