import Main_PolicyTerminalVector
import Main_PolicyPhysicalPrice
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def fullAdj (g : Graph) (i j : Fin g.units.size) : ℝ := if g.adj i.val j.val then 1 else 0

theorem valid_full_graph (g : Graph) (good : g.valid=true) :
    g.units.toList.sum≠0 ∧ (∀ i : Fin g.units.size,0<g.units[i.val]) ∧ symm (fullAdj g) ∧ ∀ i,fullAdj g i i=0 := by
  unfold Graph.valid at good
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,List.mem_range] at good
  obtain ⟨⟨⟨_,size⟩,positive⟩,edges⟩:=good
  have pos (i : Fin g.units.size) : 0<g.units[i.val] := by
    have old : g.units.toList.all (· > 0)=true := by simpa using positive
    exact of_decide_eq_true (List.all_eq_true.mp old _ (List.getElem_mem (l:=g.units.toList) (by exact i.isLt)))
  have first : g.units[0]∈g.units.toList := List.getElem_mem (l:=g.units.toList) (by exact size)
  refine ⟨((pos ⟨0,size⟩).trans_le (List.le_sum_of_mem first)).ne',pos,?_,?_⟩
  · intro i j
    unfold fullAdj;rw [((edges i.val i.isLt).2 _ j.isLt).1]
  · intro i
    have diag : g.adj i.val i.val=false := by simpa using (edges i.val i.isLt).1.1
    simp [fullAdj,diag]

theorem terminal_real_energy (g : Graph) (s : State) (x : ℕ→ℝ) (truth : FaceState g s x)
    (num den : ℕ) (good : g.valid=true) (ok : terminal g s num den=true) :
    SparseHalfSuite.energy (fullAdj g) (fun i=>x i.val)=(num:ℝ)/den ∧ 1/50<(num:ℝ)/den := by
  obtain ⟨positive,_,sy,diag⟩:=valid_full_graph g good
  have matchSite:=terminal_vector_matches g s x truth num den positive ok
  have same : (fun i : Fin g.units.size=>x i.val)=(fun i=>terminalVector g s i.val) := by
    funext i;exact matchSite i.val i.isLt
  have eq:=graph_physical_price g (terminalVector g s) (fullAdj g) (fun _ _=>rfl) sy diag
  rw [same,←eq];exact terminal_exact g s num den positive ok

theorem strict_physical_child (g : Graph) (l r : State) (x y : ℕ→ℝ)
    (left : FaceState g l x) (right : FaceState g r y) (good : g.valid=true)
    (pass : (g.E l.f).hi<(g.E r.f).lo) :
    SparseHalfSuite.energy (fullAdj g) (fun i=>x i.val)<SparseHalfSuite.energy (fullAdj g) (fun i=>y i.val) := by
  obtain ⟨_,_,sy,diag⟩:=valid_full_graph g good
  rw [←graph_physical_price g x (fullAdj g) (fun _ _=>rfl) sy diag,←graph_physical_price g y (fullAdj g) (fun _ _=>rfl) sy diag]
  have low:=(graph_price_sound g l.f x left.enclosed).2
  have high:=(graph_price_sound g r.f y right.enclosed).1
  apply (mul_lt_mul_right scale_pos).mp
  exact low.trans_lt ((show ((g.E l.f).hi:ℝ)<(g.E r.f).lo by exact_mod_cast pass).trans_le high)
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.valid_full_graph
#print axioms SparseHalfSuite.ReplayBounds.terminal_real_energy
#print axioms SparseHalfSuite.ReplayBounds.strict_physical_child

