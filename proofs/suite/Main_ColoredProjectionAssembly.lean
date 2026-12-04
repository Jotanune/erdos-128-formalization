import Main_ColoredProjectionExpectation
import Main_ColoredProjectionOwners
import Main_ColoredAuxiliaryPrices
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger Cuts
noncomputable section

theorem auxMean_div {n:Nat} (F:AuxMask n→ℝ) (a:AuxMask n) (c:ℝ):
    auxMean (fun z=>F z/c) a=auxMean F a/c:=by
  simp only [auxMean,symmetrize,div_eq_mul_inv,←Finset.sum_mul]
  ring

theorem physical_projection {I α:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (w:V I) (hw:capacities w) (S H:Finset I) {n:Nat} (s:SmallAtlas n) (hn:0<n)
    (ps:s.perms hn=true) (rank:rankCheck s hn=true) (flag:Nat)
    (cover:∀ u:Fin n→I,∃ k:Fin s.owner.size,∃ p:Equiv.Perm (Fin n),
      auxObservation E S H u=auxPull (s.rep k) p ∧ prefixOwner flag (observation E S u)=some (atN s.owner k))
    (fs:List α) (num:α→AuxMask n→Int) (tab:LowerTable) (ok:smallTableCheck s hn fs num (some tab)=true)
    (physical:∀ f∈fs,0≤average (sample w n) (fun u=>(num f (auxObservation E S H u):ℝ)/23500000))
    (weights prices tops:Weights) (mult common raw:Int) (off:Nat) (es:List Entry)
    (good:projectionWeights weights tab.rowDiv prices mult common=true)
    (replay:projectionEntries off raw common tops tab.owners tab.cols prices=some es):
    0≤average (sample w n) (fun u=>(atW tops ((prefixOwner flag (observation E S u)).getD 0):ℝ)/common):=by
  classical
  choose key perm eq own using cover
  let fields (j:Fin fs.length) (a:AuxMask n):ℝ:=(num fs[j] a:ℝ)/23500000
  let μ (j:Fin fs.length):ℝ:=(atW weights j:ℝ)/mult
  let bound (k:Fin s.owner.size):ℝ:=(atW tops (atN s.owner k):ℝ)/common
  have dims:tab.cols.size=s.owner.size:=by
    simp only [smallTableCheck,Bool.and_eq_true,beq_iff_eq] at ok;exact ok.1.1.1.2
  have size (k:Fin s.owner.size):k.val<tab.cols.size:=dims.symm▸k.isLt
  have non (j:Fin fs.length):0≤μ j:=by
    have sizes:=ok
    simp only [smallTableCheck,Bool.and_eq_true,beq_iff_eq] at sizes
    have ws:=good
    simp only [projectionWeights,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ws
    have small:j.val<weights.size:=by rw [ws.1.1.2,sizes.1.1.2];exact j.isLt
    have h:=(projection_weights good small).1
    have positive:0≤atW weights j:=by simpa only [atW,getElem?_pos weights j.val small,Option.getD_some] using h
    exact div_nonneg (by exact_mod_cast positive) (by exact_mod_cast ws.1.1.1.1.le)
  have maximum (k:Fin s.owner.size):(∑ j,μ j*auxMean (fields j) (s.rep k))≤bound k:=by
    simp only [fields,auxMean_div,μ,bound]
    exact projection_envelope s hn ps rank fs num tab ok weights prices tops mult common raw off es good replay k (size k)
  have pay:=folded_extension E S H w hw (fun t:Fin s.owner.size=>s.rep t) key
    (fun u=>⟨perm u,eq u⟩) fields μ non (fun j=>physical fs[j] (List.getElem_mem _)) bound maximum
  simpa only [own,Option.getD_some,bound] using pay
end
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.auxMean_div
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.physical_projection
