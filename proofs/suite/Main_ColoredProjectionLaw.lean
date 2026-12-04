import Main_ColoredFeatureOrbit
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section
variable {I : Type} [Fintype I]

def dropSite {n : ℕ} (u : Fin (n+1)→I) (i : Fin n):I:=u i.castSucc
theorem drop_last_draw (w : V I) (hw : capacities w) (n : ℕ) (f : V (Fin n→I)) :
    average (sample w (n+1)) (fun u=>f (dropSite u))=average (sample w n) f := by
  let e: (Fin (n+1)→I) ≃ I×(Fin n→I):=(Fin.snocEquiv (fun _=>I)).symm
  let H (p : I×(Fin n→I)):=w p.1*(sample w n p.2*f p.2)
  have rearrange (u : Fin (n+1)→I) : sample w (n+1) u*f (dropSite u)=H (e u):=by
    unfold sample;rw [Fin.prod_univ_castSucc]
    change _ = w (u (Fin.last n))*((∏ i : Fin n,w (u i.castSucc))*f (dropSite u));ring
  change (∑ u,sample w (n+1) u*f (dropSite u))=_
  simp_rw [rearrange];rw [e.sum_comp,Fintype.sum_prod_type];unfold H;simp_rw [←mul_sum]
  change (∑ i,w i*average (sample w n) f)=_
  rw [←sum_mul,hw.2,one_mul]

/-- Every payoff of an auxiliary type has the same expectation after
averaging over the order-six relabellings and then forgetting sites. -/
theorem six_five_four_marginals (w : V I) (hw : capacities w) (f : V (Fin 5→I)) (g : V (Fin 4→I)) :
    average (sample w 6) (symmetrize (fun u=>f (dropSite u)))=average (sample w 5) f ∧
    average (sample w 6) (symmetrize (fun u=>g (dropSite (dropSite u))))=average (sample w 4) g := by
  constructor
  · rw [expectation_symmetrize,drop_last_draw w hw]
  · rw [expectation_symmetrize,drop_last_draw w hw 5 (fun u=>g (dropSite u)),drop_last_draw w hw]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.drop_last_draw
#print axioms SparseHalfSuite.ColoredCuts.six_five_four_marginals
