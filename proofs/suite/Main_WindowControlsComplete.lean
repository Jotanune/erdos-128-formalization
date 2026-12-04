import Main_WindowControlsGroup00
import Main_WindowControlsGroup03
import Main_WindowControlsGroup06
import Main_WindowControlsGroup09
import Main_WindowControlsGroup10
import Main_WindowControlsGroup11
import Main_WindowControlsGroup12
import Main_WindowControlsGroup13
import Main_WindowControlsGroup14
import Main_WindowControlsGroup18
import Main_WindowControlsGroup22
import Main_WindowControlsGroup26
import Main_WindowControlsGroup30
import Main_WindowControlsGroup34
import Main_WindowControlsGroup38
import Main_WindowControlsPaired

namespace SparseHalfSuite.CriticalControls
open SpectralReplay R3Window

def records : List Record := group00 ++ group03 ++ group06 ++ group09 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group18 ++ group22 ++ group26 ++ group30 ++ group34 ++ group38
def halfCross (r : Record) : Bool := match r.entry.2 with | .shore _ _ h => h | _ => false
def scale (r : Record) : Bool := match r.entry.2 with | .mode _ => true | _ => false

theorem all_valid : records.all validRecord=true := by
  simp only [records,List.all_append,verifies00,verifies03,verifies06,verifies09,verifies10,verifies11,verifies12,verifies13,verifies14,verifies18,verifies22,verifies26,verifies30,verifies34,verifies38,Bool.and_self]

theorem selected_densities : ∀ r∈records, r.entry.1.valid=true ∧
    2486/10000≤2*bill r.entry.1 (weight r.entry.1) ∧
    2*bill r.entry.1 (weight r.entry.1)≤3197/10000 := by
  intro r hr
  have h := List.all_eq_true.mp all_valid r hr
  simp only [validRecord,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.2.1,h.2.2.1⟩

theorem fixed_control_census :
    records.map Record.entry=R3WindowData.rows ∧ records.length=42 ∧
    (records.filter scale).length=16 ∧ (records.filter (fun r => !scale r && !halfCross r)).length=25 ∧
    records.filter halfCross=[control13] ∧ (records.filter (fun r => decide (r.budget≤1/50))).length=31 ∧
    ∀ r∈records, ∃ f∈halves (caps r.entry.1), energy (adjacency r.entry.1) f≤(r.budget:ℝ) ∧
      beta (adjacency r.entry.1) (caps r.entry.1)≤(r.budget:ℝ) ∧ r.budget<3/125 := by
  refine ⟨rfl,by decide +kernel,by decide +kernel,by decide +kernel,rfl,by decide +kernel,?_⟩
  intro r hr
  exact actual_witness (List.all_eq_true.mp all_valid r hr)

#print axioms SparseHalfSuite.CriticalControls.selected_densities
#print axioms SparseHalfSuite.CriticalControls.all_valid
#print axioms SparseHalfSuite.CriticalControls.fixed_control_census
end SparseHalfSuite.CriticalControls
