import Main_PolicyBankFold
import Main_PolicyTreeUniversal
import Main_PolicyArchivedBill
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def treeThreshold (d : R2Replay.Data) (ps : List (ℕ×Proposal)) (bits : Array ℕ) (depth : ℕ) (bound : ℤ) :=
  let check:=do
    let dirs ← R2Replay.bank d ps
    R2Replay.tree d.graph dirs bits (initial d.graph) 0 depth
  match check with
  | none=>false
  | some v=>50*v>R2Replay.scale && v≥bound

theorem certificate_mean (d : R2Replay.Data) (ps : List (ℕ×Proposal)) (bits : Array ℕ) (depth : ℕ) (bound : ℤ)
    (pass : treeThreshold d ps bits depth bound=true) :
    ∃ (dirs : Array Vec) (M : ℝ),R2Replay.bank d ps=some dirs ∧
      TreeMean d.graph dirs bits 0 depth (initial d.graph) (fun i=>vertexWeight d.graph i/2) M ∧ (bound:ℝ)/(R2Replay.scale:ℝ)≤M ∧
      ∀ K,TreeMean d.graph dirs bits 0 depth (initial d.graph) (fun i=>vertexWeight d.graph i/2) K → (bound:ℝ)/(R2Replay.scale:ℝ)≤K := by
  cases bank : R2Replay.bank d ps with
  | none=>simp [treeThreshold,bank] at pass
  | some dirs=>
    cases walk : R2Replay.tree d.graph dirs bits (initial d.graph) 0 depth with
    | none=>simp [treeThreshold,bank,walk] at pass
    | some bill=>
      have accepted : bound≤bill := by
        have both : (50*bill>R2Replay.scale ∧ bill≥bound) := by simpa [treeThreshold,bank,walk] using pass
        exact both.2
      have args:=bank
      unfold R2Replay.bank at args
      have valid:=(checked_guard _ _ _).mp args |>.1
      simp only [R2Replay.admissible,Bool.and_eq_true] at valid
      have good:=valid.1.1
      obtain ⟨non,pos,_,_⟩:=valid_full_graph d.graph good
      obtain ⟨M,tree,lower⟩:=physical_tree_mean d.graph dirs bits good (bank_physical d ps dirs bits bank)
        0 depth (initial d.graph) _ (initial_face d.graph non pos) bill walk
      have price : (bound:ℝ)/(R2Replay.scale:ℝ)≤(bill:ℝ)/(R2Replay.scale:ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast accepted) (by norm_num [R2Replay.scale])
      exact ⟨dirs,M,rfl,tree,price.trans lower,fun _ law=>price.trans (all_tree_means _ _ _ good law bill walk)⟩

theorem threshold_of_bill (d : R2Replay.Data) (ps : List (ℕ×Proposal)) (bits : Array ℕ) (depth : ℕ) (bound bill : ℤ)
    (ok : (do let a ← R2Replay.bank d ps;R2Replay.tree d.graph a bits (initial d.graph) 0 depth)=some bill)
    (le : bound≤bill) (strict : R2Replay.scale<50*bound) : treeThreshold d ps bits depth bound=true := by
  dsimp only [treeThreshold];rw [ok]
  simp only [Bool.and_eq_true,decide_eq_true_eq];exact ⟨by linarith,le⟩

attribute [local irreducible] R2Replay.bank R2Replay.tree R2Data.ps R2Data.bits R2Data.mdata
set_option maxRecDepth 8192 in
theorem archived_tree_mean :
    ∃ (dirs : Array Vec) (M : ℝ),R2Replay.bank R2Data.mdata R2Data.ps=some dirs ∧
      TreeMean R2Data.mdata.graph dirs R2Data.bits 0 14 (initial R2Data.mdata.graph)
        (fun i=>vertexWeight R2Data.mdata.graph i/2) M ∧ 806898503/40000000000≤M ∧
      ∀ K,TreeMean R2Data.mdata.graph dirs R2Data.bits 0 14 (initial R2Data.mdata.graph) (fun i=>vertexWeight R2Data.mdata.graph i/2) K → 806898503/40000000000≤K := by
  obtain ⟨bill,checked,price⟩:=archived_bill
  have receipt:=threshold_of_bill R2Data.mdata R2Data.ps R2Data.bits 14 20172462575 bill checked price (by decide)
  obtain ⟨dirs,M,bank,tree,lower,others⟩:=certificate_mean _ _ _ _ _ receipt
  have eq : (806898503/40000000000:ℝ)=(20172462575:ℝ)/(R2Replay.scale:ℝ) := by norm_num [R2Replay.scale]
  exact ⟨dirs,M,bank,tree,eq.trans_le lower,fun K law=>eq.trans_le (others K law)⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.threshold_of_bill
#print axioms SparseHalfSuite.ReplayBounds.certificate_mean
#print axioms SparseHalfSuite.ReplayBounds.archived_tree_mean
