import Main_PolicyBankModes
import Main_PolicyMartingaleCertificate
import Main_PolicyPhysicalCurvature
import Main_PolicyPhysicalMedian
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

abbrev ModalMean (data : R2Replay.Data) (dirs : Array Vec) (bits : Array ℕ) :=
  TreeWith data.graph dirs bits (fun s=>CorrectedChoice data s.active)

theorem modal_mean (data : R2Replay.Data) (ps : List (ℕ×Proposal)) (bank : Array Vec) (bits : Array ℕ)
    (accepted : R2Replay.bank data ps=some bank) (good : data.graph.valid=true)
    (fuel : ℕ) (bill : ℤ) (ok : R2Replay.tree data.graph bank bits (initial data.graph) 0 fuel=some bill) :
    ∃ M,ModalMean data bank bits 0 fuel (initial data.graph) (fun i=>vertexWeight data.graph i/2) M ∧ (bill:ℝ)/(R2Replay.scale:ℝ)≤M := by
  let g:=data.graph
  obtain ⟨non,pos,_,_⟩:=valid_full_graph g good
  apply selected_tree_mean g bank bits good (fun s=>CorrectedChoice data s.active) (fun s=>CanonicalSites g s.active)
    (fun s t v i can hit=>canonical_endpoint g s t v i can hit) _ 0 fuel (initial g) _ (initial_face g non pos) (canonical_initial g) bill ok
  intro s x j n v can truth path
  have original:=path
  unfold R2Replay.tree at path
  let h:=bank[R2Replay.mask s.active]!
  have size : h.size=s.active.size := beq_iff_eq.mp ((checked_guard _ _ _).mp path).1
  obtain ⟨l,_,_,_,hit,_,_,_,_⟩:=fork_decoder _ _ _ _ _ _ _ original
  have seen:=(passed_endpoint _ _ l _ _ hit).1
  have used : h≠#[] := by
    intro empty;rw [empty] at size
    change 0=s.active.size at size
    omega
  have index (i : Fin s.active.size) : s.active[i.val]!<g.units.size := by
    rw [getElem!_pos s.active i.val i.isLt];exact truth.indices _ (List.getElem_mem (l:=s.active.toList) (by exact i.isLt))
  exact physical_bank_mode data ps bank s.active can index good accepted used

theorem modal_bound_of_bill (data : R2Replay.Data) (ps : List (ℕ×Proposal)) (bits : Array ℕ) (depth : ℕ) (bill : ℤ)
    (run : (do let bank ← R2Replay.bank data ps;R2Replay.tree data.graph bank bits (initial data.graph) 0 depth)=some bill) :
    ∃ (bank : Array Vec) (M : ℝ),R2Replay.bank data ps=some bank ∧
      ModalMean data bank bits 0 depth (initial data.graph) (fun i=>vertexWeight data.graph i/2) M ∧
      ∀ K,ModalMean data bank bits 0 depth (initial data.graph) (fun i=>vertexWeight data.graph i/2) K → (bill:ℝ)/(R2Replay.scale:ℝ)≤K := by
  cases accepted : R2Replay.bank data ps with
  | none=>simp [accepted] at run
  | some bank=>
    have path : R2Replay.tree data.graph bank bits (initial data.graph) 0 depth=some bill := by simpa [accepted] using run
    have read:=accepted;unfold R2Replay.bank at read
    have guards:=((checked_guard _ _ _).mp read).1
    simp only [R2Replay.admissible,Bool.and_eq_true] at guards
    have good:=guards.1.1
    obtain ⟨M,tree,_⟩:=modal_mean data ps bank bits accepted good depth bill path
    exact ⟨bank,M,rfl,tree,fun _ law=>all_tree_means _ _ _ good law bill path⟩

set_option maxRecDepth 8192 in
theorem archived_modal_barrier :
    ∃ (dirs : Array Vec) (M : ℝ),R2Replay.bank R2Data.mdata R2Data.ps=some dirs ∧
      ModalMean R2Data.mdata dirs R2Data.bits 0 14 (initial R2Data.mdata.graph) (fun i=>vertexWeight R2Data.mdata.graph i/2) M ∧
      ∀ K,ModalMean R2Data.mdata dirs R2Data.bits 0 14 (initial R2Data.mdata.graph) (fun i=>vertexWeight R2Data.mdata.graph i/2) K →
        806898503/40000000000≤K := by
  obtain ⟨v,run,price⟩:=archived_bill
  obtain ⟨bank,M,accepted,law,all⟩:=modal_bound_of_bill R2Data.mdata R2Data.ps R2Data.bits 14 v run
  refine ⟨bank,M,accepted,law,fun K h=>?_⟩
  have low : (20172462575:ℝ)/R2Replay.scale≤(v:ℝ)/R2Replay.scale := div_le_div_of_nonneg_right (by exact_mod_cast price) (by norm_num [R2Replay.scale])
  exact (by norm_num [R2Replay.scale] : (806898503/40000000000:ℝ)=(20172462575:ℝ)/(R2Replay.scale:ℝ)).trans_le (low.trans (all K h))
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.modal_mean
#print axioms SparseHalfSuite.ReplayBounds.modal_bound_of_bill
#print axioms SparseHalfSuite.ReplayBounds.archived_modal_barrier
