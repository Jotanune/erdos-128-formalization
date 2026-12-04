import Main_RepairedModeNumeric
import Main_RepairedSimple
namespace SparseHalfSuite.RepairedPhysical
open SparseHalfSuite.ReplayBounds SpectralReplay R3Spectral Finset
noncomputable section
set_option maxRecDepth 8000

def a : V (Fin 18) := realWeights graph sites
def H : M (Fin 18) := activeReal graph sites
def deg := image H a
def K := fullStiffness H a deg
def B := fullMass a
def cutoff : ℝ := (R4Repaired.spectrum.alpha:ℝ)/scale

theorem site_index (i : Fin 18) : sites[i.val]! = i.val := by
  have p : ∀ j : Fin 18,sites[j.val]! = j.val := by decide +kernel
  exact p i
theorem site_weight (i : Fin 18) : a i=vertexWeight graph i.val := by
  change (graph.units[sites[i.val]!]!:ℝ)/_ = _
  rw [site_index];rfl

theorem archive_mode :
    ∃ (e : V (Fin 18)) (lam b : ℝ),form B e e=1 ∧ PSD (pencil K B lam) ∧
      (∀ i,row K e i=lam*row B e i) ∧ (fun i=>b*e i)≠0 ∧
      ∀ i : Fin 18,Encloses (SpectralReplay.get boxes i.val) (b*e i/a i) := by
  have good : graph.valid=true := by decide +kernel
  have inds : ∀ i : Fin sites.size,sites[i.val]!<graph.units.size := by decide +kernel
  have mass : graph.units.toList.sum≠0 := by decide +kernel
  have bill := mode_data
  unfold modeData at bill
  cases run : lobeBoxes graph sites R4Repaired.spectrum with
  | none => simp [run] at bill
  | some h =>
    rw [run] at bill
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,decide_eq_true_eq] at bill
    obtain ⟨e,lam,b,norm,minimal,eig,nz,enc⟩:=lobe_mode graph sites R4Repaired.spectrum h good inds run
    refine ⟨e,lam,b,norm,minimal,eig,nz,?_⟩
    intro i
    have facts:=bill.2 i.val i.isLt
    have w := graph_weight_read graph mass i.val (show i.val<18 from i.isLt)
    rw [←site_weight i] at w
    have est := quotient (enc.2 i) w facts.1.1
    exact ⟨(by exact_mod_cast facts.1.2 : ((SpectralReplay.get boxes i.val).lo:ℝ)≤_).trans est.1,
      est.2.trans (by exact_mod_cast facts.2)⟩

theorem mode_simple (e : V (Fin 18)) (lam : ℝ) (norm : form B e e=1)
    (ps : PSD (pencil K B lam)) (eig : ∀ i,row K e i=lam*row B e i) :
    lam<cutoff ∧ ∀ z : V (Fin 18),(∀ i,row K z i=lam*row B z i) → ∃ k : ℝ,∀ i,z i=k*e i := by
  let A:=activeMatrix graph sites
  let w:=localWeights graph sites
  let D:=applied A w
  have good : graph.valid=true := by decide +kernel
  have inds : ∀ i : Fin sites.size,sites[i.val]!<graph.units.size := by decide +kernel
  obtain ⟨mass,sy,_⟩:=valid_active_law graph sites good inds
  have wa : VecTruth w a := weights_truth graph sites inds mass
  have rows : MatTruth A H := active_truth graph sites
  have dv : VecTruth D deg := applied_truth A H w a rows wa
  have mob : ∀ i : Fin 18,0<(SpectralReplay.get w i.val).lo ∧ (SpectralReplay.get w i.val).hi≤unitScale := by decide +kernel
  have data:=full_pencil_data A w D H a deg rows wa dv (fun i=>(mob i).1) R4Repaired.spectrum.alpha
  have ok : oneNegative (activePencil A w D w 18 18 true R4Repaired.spectrum.alpha)=true := by
    have bill:=mode_data
    unfold modeData at bill
    cases run : lobeBoxes graph sites R4Repaired.spectrum with
    | none => simp [run] at bill
    | some h =>
      unfold lobeBoxes at run
      dsimp only at run
      split at run
      next guards => exact guards.2.2.2.1
      next => cases run
  have sym:=full_forms_symmetric H sy a deg
  have co (u : V (Fin 18)) (i : Fin 18) : (u i)^2≤form B u u := by
    have limits j:=mobility_bounds (wa.2 j) (mob j).1 (mob j).2
    rw [B,full_metric];exact metric_coordinate a u (fun k=>(limits k).1) (fun k=>(limits k).2) i
  exact simple_least _ _ _ sym.2 sym.1 co cutoff data.1 data.2 ok e lam norm ps eig

end
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.site_index
#print axioms SparseHalfSuite.RepairedPhysical.site_weight
#print axioms SparseHalfSuite.RepairedPhysical.archive_mode
#print axioms SparseHalfSuite.RepairedPhysical.mode_simple
