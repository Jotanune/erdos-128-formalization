import Main_ControlExtremaWagnerData
import Main_ControlExtremaBatchCase006
import Main_SphericalExactExamples
open R3Spectral
namespace SparseHalfSuite.ControlExtrema
open WagnerHundred

theorem wagner_hundred :
    beta (fun i j=>(adjacency i j:ℝ)) (weights (fun _=>1) 100)=(143:ℝ)/10000 := by
  rw [reduced_value]
  have edges : ∀ i j:Fin 8,edgesSmall i j=Fixed006.data.a i j := by decide +kernel
  have masses : ∀ i:Fin 8,weightsSmall i=Fixed006.data.u i := by decide +kernel
  have ma : (fun i j=>(edgesSmall i j:ℝ))=(fun i j=>(Fixed006.data.a i j:ℝ)) := by
    funext i j;rw [edges i j]
  have wu : weights weightsSmall 100=weights Fixed006.data.u Fixed006.data.n := by
    rw [funext masses];rfl
  rw [ma,wu]
  exact Fixed006.exact_fraction

theorem higman_sims_hundred :
    beta (FiniteCheck.realMatrix (SphericalExact.adj R2Controls.g1 (n:=100))) (Regular.uniform (Fin 100))=7/400 :=
  SphericalExact.higman_sims_exact.1

end SparseHalfSuite.ControlExtrema
#print axioms SparseHalfSuite.ControlExtrema.wagner_hundred
#print axioms SparseHalfSuite.ControlExtrema.higman_sims_hundred
