import Main_RepairedTwin
import Main_RepairedAllScales
import Main_RepairedOrientation
import Main_RepairedShoreOrientation
import Main_WindowControlsPaired
namespace SparseHalfSuite.RepairedPhysical
open SparseHalfSuite.ReplayBounds R3Spectral
noncomputable section

def possibleBudgets (x : Site→ℝ) : Set ℝ :=
  possibleRepaired x ∪ Set.range (fun t : ℝ=>clippedCharge graph (extend x) t)

theorem charge_rescale (x : Site→ℝ) (c t : ℝ) :
    clippedCharge graph (extend (fun i=>c*x i)) t=clippedCharge graph (extend x) (t*c) := by
  have move : clippedSite (extend (fun i=>c*x i)) t=clippedSite (extend x) (t*c) := by
    funext i;simp only [clippedSite,extend,mul_assoc]
  dsimp only [clippedCharge];rw [move]

theorem budget_minimum {x : Site→ℝ} (box : Boxed x) (twins : x 16=x 17)
    {c : ℝ} (hc : c≠0) : IsLeast (possibleBudgets (fun i=>c*x i)) (4306971/164738000) := by
  obtain ⟨shores,_⟩:=modal_shore_minima box twins hc
  refine ⟨Or.inl shores.1,?_⟩
  rintro q (shore|⟨t,rfl⟩)
  · exact shores.2 shore
  · change (4306971/164738000:ℝ)≤clippedCharge graph (extend (fun i=>c*x i)) t
    rw [charge_rescale]
    rcases le_total 0 (t*c) with pos|neg
    · exact (all_scales x box _ pos).le
    · have h:=all_scales x box (-(t*c)) (neg_nonneg.mpr neg)
      rw [charge_switch] at h;exact h.le

theorem least_mode_obstruction :
    ∃ lam : ℝ,PSD (pencil K B lam) ∧ (∃ e : V Site,form B e e=1 ∧ ∀ i,row K e i=lam*row B e i) ∧
      ∀ z : V Site,z≠0 → (∀ i,row K z i=lam*row B z i) →
        IsLeast (possibleBudgets (fun i=>z i/a i)) (4306971/164738000) ∧
        IsLeast (possibleOld (fun i=>z i/a i)) (4484721/164738000) := by
  obtain ⟨e,lam,b,norm,mn,eig,nz,box⟩:=archive_mode
  obtain ⟨low,line⟩:=mode_simple e lam norm mn eig
  have twin:=twin_coordinates e lam low eig
  have weights : a 16=a 17 := by rw [site_weight,site_weight];rfl
  let x:=fun i=>b*e i/a i
  have twins : x 16=x 17 := by dsimp [x];rw [twin,weights]
  have bn : b≠0 := by
    intro h;apply nz;funext i;simp [h]
  refine ⟨lam,mn,⟨e,norm,eig⟩,?_⟩
  intro z zn ez
  obtain ⟨k,ratio⟩:=line z ez
  have kn : k≠0 := by
    intro h;apply zn;funext i;simpa [h] using ratio i
  have same : (fun i=>z i/a i)=(fun i=>(k/b)*x i) := by
    funext i;rw [ratio i]
    dsimp [x];rw [←mul_div_assoc,←mul_assoc,div_mul_cancel₀ k bn]
  rw [same]
  exact ⟨budget_minimum box twins (div_ne_zero kn bn),(modal_shore_minima box twins (div_ne_zero kn bn)).2⟩

theorem physical_obstruction :
    (49/2000:ℝ)<4306971/164738000 ∧
    2*CriticalControls.bill graph (CriticalControls.weight graph)=1191/4018 ∧
    beta (CriticalControls.adjacency graph) (CriticalControls.caps graph)≤(1224/82369:ℝ) ∧
    (1224/82369:ℝ)<1/50 := by
  exact ⟨by norm_num,CriticalControls.same_edges_different_weights.2.2.2,CriticalControls.changed_physical.1,by norm_num⟩
end
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.charge_rescale
#print axioms SparseHalfSuite.RepairedPhysical.budget_minimum
#print axioms SparseHalfSuite.RepairedPhysical.least_mode_obstruction
#print axioms SparseHalfSuite.RepairedPhysical.physical_obstruction
