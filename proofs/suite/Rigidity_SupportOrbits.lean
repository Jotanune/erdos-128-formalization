import Rigidity_SupportAccepted
import Rigidity_SupportOrbit0
import Rigidity_SupportOrbit1
import Rigidity_SupportOrbit2
import Rigidity_SupportOrbit3
import Rigidity_SupportOrbit4
import Rigidity_SupportOrbit5
import Rigidity_SupportOrbit6
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
noncomputable section

def representatives : Finset ℕ := {0,5,9,13,27,45,54}

theorem reduce_to_seven {b : ℝ} (known : ∀ m∈representatives,OrbitBound m b)
    (S : Finset (Fin 20)) (core : canonical⊆S) (w : V (Fin 20)) (law : Admissible S w) :
    beta (massMatrix graph) w≤b := by
  obtain ⟨m,vm,eq⟩:=(support_classification S core).mp ⟨w,law⟩
  let m0:=m.val
  have vm0 : m0∈viable:=vm
  have cases : m0∈({0} : Finset ℕ) ∨ m0∈({5,40,80,130} : Finset ℕ) ∨ m0∈({9,18,36,192} : Finset ℕ) ∨ m0∈({13,37,41,44,82,146,194,208} : Finset ℕ) ∨ m0∈({27,228} : Finset ℕ) ∨ m0∈({45,210} : Finset ℕ) ∨ m0∈({54,201} : Finset ℕ) := by
    revert vm0;clear_value m0
    have cover : ∀ k∈viable,k∈({0} : Finset ℕ) ∨ k∈({5,40,80,130} : Finset ℕ) ∨ k∈({9,18,36,192} : Finset ℕ) ∨ k∈({13,37,41,44,82,146,194,208} : Finset ℕ) ∨ k∈({27,228} : Finset ℕ) ∨ k∈({45,210} : Finset ℕ) ∨ k∈({54,201} : Finset ℕ) := by decide +kernel
    exact cover m0
  have proper : Admissible (active m0) w:=eq.symm ▸ law
  rcases cases with h|h|h|h|h|h|h
  · exact Orbit0.orbit_bound (known 0 (by decide)) m0 h w proper
  · exact Orbit1.orbit_bound (known 5 (by decide)) m0 h w proper
  · exact Orbit2.orbit_bound (known 9 (by decide)) m0 h w proper
  · exact Orbit3.orbit_bound (known 13 (by decide)) m0 h w proper
  · exact Orbit4.orbit_bound (known 27 (by decide)) m0 h w proper
  · exact Orbit5.orbit_bound (known 45 (by decide)) m0 h w proper
  · exact Orbit6.orbit_bound (known 54 (by decide)) m0 h w proper

end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.reduce_to_seven
