import Main_FlagMassPhysical
import Main_FlagMassRow0
import Main_FlagMassRow1
import Main_FlagMassRow2
import Main_FlagMassRow3
import Main_FlagMassRow4
import Main_FlagMassRow5
import Main_FlagMassRow6
import Main_FlagMassRow7
open Finset R3Spectral
namespace SparseHalfSuite.FlagMass
noncomputable section
def center : Fin 8→ℝ := ![51/100,53/100,14/25,3/5,13/20,7/10,39/50,22/25]
def crossCoeff : Fin 8→ℝ := ![189/4,57/4,63/10,33/10,19/10,5/4,4/5,1/2]
def outsideCoeff : Fin 8→ℝ := ![19/10,23/20,7/10,9/20,3/10,1/4,3/20,1/10]

theorem eight_purchases {I : Type} [Fintype I] (A : M I) (sy : symm A) (nn : ∀ i j,0≤A i j)
    (u v : V I) (un : ∀ i,0≤u i) (vn : ∀ i,0≤v i) (law : capacities (fun i=>u i+v i)) (j : Fin 8) :
    let m := ∑ i,u i
    4*m^2*beta A (fun i=>u i+v i)≤energy A u+crossCoeff j*(m-center j)^2*form A u v+outsideCoeff j*(m-center j)^2*energy A v := by
  apply square_mass_purchase A sy nn u v un vn law
  · fin_cases j <;> norm_num [crossCoeff]
  · fin_cases j <;> norm_num [outsideCoeff]
  · fin_cases j
    · exact mass_guard_0
    · exact mass_guard_1
    · exact mass_guard_2
    · exact mass_guard_3
    · exact mass_guard_4
    · exact mass_guard_5
    · exact mass_guard_6
    · exact mass_guard_7
end
end SparseHalfSuite.FlagMass
#print axioms SparseHalfSuite.FlagMass.eight_purchases
