import Main_ForestCutParts
import Main_ForestBlockObservables
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem physical_forest_coordinates (P : M X) (G : M Y) (R : X→Y→Bool) (π : V X) (ν : V Y)
    (p : capacities π) (v : capacities ν) {x y : ℝ} (xp : 0<x) (yp : 0<y) (total : x+y=1) :
    let A := blockGraph P G (fun a i=>bit (R a i))
    let w := mixedMass x y π ν
    symm A →
    pairSum ν G=2*energy A (shore w firstShoreᶜ)/y^2 ∧
    x^2*pairSum π P/2=energy A (shore w firstShore) ∧
    average π (fun a=>average ν (fun i=>bit (R a i)))=(energy A w-insideCost A w firstShore)/(x*y) := by
  intro A w sym
  obtain ⟨mx,my,_,eY,_,ell,_⟩:=normalized_first_fields P G R π ν p v xp yp
  have wu := mixed_probability π ν p v xp.le yp.le total
  have moment := priced_moments A sym wu firstShore mx my xp yp
  have cut := first_shore_cost P G (fun a i=>bit (R a i)) π ν x y
  change energy A (shore w firstShore)+energy A (shore w firstShoreᶜ)=_ at cut
  refine ⟨?_,?_,?_⟩
  · rw [eY];field_simp
  · rw [eY] at cut;linarith only [cut]
  · exact ell.symm.trans moment.2.2.2.2
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.physical_forest_coordinates
