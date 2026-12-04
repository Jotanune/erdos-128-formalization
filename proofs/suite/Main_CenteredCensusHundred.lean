import Main_CenteredCensusSigned
import Main_CenteredCensusValue
open R3Spectral
namespace SparseHalfSuite.CenteredCensus
open FiniteCheck Regular SphericalExact

/-- Uniform Higman--Sims attains the centered optimum on the same adjacency
matrix as the uncentered example. -/
theorem higman_sims_centered :
    let A:=realMatrix (adj R2Controls.g1 (n:=100))
    let w:=uniform (Fin 100)
    centeredValue A w=7/100 := by
  let A:=realMatrix (adj R2Controls.g1 (n:=100))
  let w:=uniform (Fin 100)
  obtain ⟨X,h,b,cost⟩:=higman_sims_trial
  have feasible : X∈centeredFeasible w := ⟨h,b⟩
  exact le_antisymm ((centered_le (A:=A) feasible).trans_eq cost)
    (SphericalExact.higman_sims_exact.2.ge.trans (sphere_le_centered feasible))

end SparseHalfSuite.CenteredCensus
#print axioms SparseHalfSuite.CenteredCensus.higman_sims_centered
