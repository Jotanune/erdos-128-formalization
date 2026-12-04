import Main_ColoredProjectionLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section
variable {I : Type} [Fintype I]

theorem integrate_last (w : V I) {n : ℕ} (f : V (Fin (n+1)→I)) :
    average (sample w (n+1)) f=
    average (sample w n) (fun u=>average w (fun v=>f (Fin.snoc u v))) := by
  let e : (Fin (n+1)→I) ≃ I×(Fin n→I):=(Fin.snocEquiv (fun _=>I)).symm
  let H (p : I×(Fin n→I)):=w p.1*(sample w n p.2*f (Fin.snoc p.2 p.1))
  have fact (u : Fin (n+1)→I) : sample w (n+1) u*f u=H (e u):=by
    unfold sample;rw [Fin.prod_univ_castSucc]
    have recover : Fin.snoc (e u).2 (e u).1=u:=e.symm_apply_apply u
    dsimp only [H];rw [recover]
    change _ = w (u (Fin.last n))*((∏ i : Fin n,w (u i.castSucc))*f u);ring
  change (∑ u,sample w (n+1) u*f u)=_
  simp_rw [fact];rw [e.sum_comp,Fintype.sum_prod_type,sum_comm]
  change (∑ u,∑ v,w v*(sample w n u*f (Fin.snoc u v)))=∑ u,sample w n u*∑ v,w v*f (Fin.snoc u v)
  apply sum_congr rfl;intro u _;rw [mul_sum];apply sum_congr rfl;intro v _;ring

theorem marked_last_pair (w : V I) (hw : capacities w) {n : ℕ} (mark : V (Fin n→I))
    (non : ∀ u,0≤mark u) (f : (Fin n→I)→I→I→ℝ)
    (bill : ∀ u,0≤average (productLaw w w) (fun p=>f u p.1 p.2)) :
    0≤average (sample w (n+2)) (fun v=>mark (dropSite (dropSite v))*
      f (dropSite (dropSite v)) (v (Fin.last n).castSucc) (v (Fin.last (n+1)))) := by
  rw [integrate_last w]
  have payoff (u : Fin (n+1)→I) : average w (fun b=>mark (dropSite (dropSite (Fin.snoc u b)))*
      f (dropSite (dropSite (Fin.snoc u b))) ((Fin.snoc u b : Fin (n+2)→I) (Fin.last n).castSucc) ((Fin.snoc u b : Fin (n+2)→I) (Fin.last (n+1))))=
      mark (dropSite u)*average w (f (dropSite u) (u (Fin.last n))) := by
    have d (b : I) : dropSite (Fin.snoc u b)=u:=by funext i;simp [dropSite]
    simp only [d,Fin.snoc_castSucc,Fin.snoc_last,avg_scale]
  simp_rw [payoff]
  rw [integrate_last w]
  have d {m : ℕ} (u : Fin m→I) (b : I) : dropSite (Fin.snoc u b)=u:=by funext i;simp [dropSite]
  simp only [d,Fin.snoc_last,avg_scale]
  apply sum_nonneg;intro u _
  apply mul_nonneg ((sample_law w hw n).1 u);apply mul_nonneg (non u)
  simpa only [product_average] using bill u
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.integrate_last
#print axioms SparseHalfSuite.ColoredCuts.marked_last_pair
