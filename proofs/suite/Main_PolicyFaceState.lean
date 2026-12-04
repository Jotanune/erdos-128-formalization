import Main_PolicyProgramAccepted
import Main_HitEnclosure
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def vertexWeight (g : Graph) (i : ℕ) : ℝ := (g.units[i]!:ℝ)/(g.units.toList.sum:ℝ)

structure FaceState (g : Graph) (s : State) (x : ℕ→ℝ) : Prop where
  size : s.f.size=g.units.size
  flags : s.high.size=g.units.size
  distinct : s.active.toList.Nodup
  indices : ∀ i∈s.active.toList,i<g.units.size
  enclosed : ∀ i<g.units.size,Encloses (SpectralReplay.get s.f i) (x i)
  free : ∀ i∈s.active.toList,0<x i ∧ x i<vertexWeight g i ∧ (s.high[i]!)=false
  fixed : ∀ i<g.units.size,i∉s.active.toList → x i=if s.high[i]! then vertexWeight g i else 0
  quota : (∑ i : Fin g.units.size,x i.val)=1/2

theorem graph_weight_read (g : Graph) (mass : g.units.toList.sum≠0) (i : ℕ) (valid : i<g.units.size) :
    Encloses (SpectralReplay.get g.W i) (vertexWeight g i) := by
  rw [Graph.W,mapped_entry _ _ _ valid]
  unfold vertexWeight;rw [getElem!_pos g.units i valid]
  simpa only [Int.cast_natCast] using ratio (g.units[i]:ℤ) (g.units.toList.sum:ℤ) (by exact_mod_cast mass)

theorem initial_face (g : Graph) (non : g.units.toList.sum≠0)
    (pos : ∀ i : Fin g.units.size,0<g.units[i.val]) :
    FaceState g (initial g) (fun i=>vertexWeight g i/2) := by
  have realpos (i : ℕ) (h : i<g.units.size) : 0<vertexWeight g i := by
    unfold vertexWeight;rw [getElem!_pos g.units i h]
    exact div_pos (by exact_mod_cast pos ⟨i,h⟩) (by exact_mod_cast Nat.pos_of_ne_zero non)
  constructor
  · simp [initial]
  · simp [initial]
  · simpa only [initial,List.toList_toArray] using (List.nodup_range : (List.range g.units.size).Nodup)
  · intro i h;simpa [initial] using h
  · intro i h
    change Encloses (SpectralReplay.get (g.units.map (fun (v : ℕ)=>Box.ratio (v:ℤ) (2*(g.units.toList.sum:ℤ)))) i) _
    rw [mapped_entry _ _ _ h]
    have v:=ratio (g.units[i]:ℤ) (2*(g.units.toList.sum:ℤ)) (mul_ne_zero (by decide) (by exact_mod_cast non))
    convert v using 1
    unfold vertexWeight;rw [getElem!_pos g.units i h];simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast];ring
  · intro i h
    have iok : i<g.units.size := by simpa [initial] using h
    exact ⟨by linarith only [realpos i iok],by linarith only [realpos i iok],by simp [initial,iok]⟩
  · intro i h none
    exact False.elim (none (by simpa [initial] using h))
  · have total : (∑ i : Fin g.units.size,(g.units[i.val]:ℝ))=(g.units.toList.sum:ℝ) := by
      rw [←List.sum_ofFn]
      have eq:=List.ofFn_getElem_eq_map g.units.toList (fun m : ℕ=>(m:ℝ))
      change (List.ofFn (fun i : Fin g.units.size=>(g.units[i.val]:ℝ)))=_ at eq
      rw [eq];simp
    have read (i : Fin g.units.size) : vertexWeight g i.val=(g.units[i.val]:ℝ)/(g.units.toList.sum:ℝ) := by
      unfold vertexWeight;rw [getElem!_pos g.units i.val i.isLt]
    simp_rw [read,div_eq_mul_inv];rw [←sum_mul,←sum_mul,total,mul_inv_cancel₀ (by exact_mod_cast non : (g.units.toList.sum:ℝ)≠0),one_mul]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.graph_weight_read
#print axioms SparseHalfSuite.ReplayBounds.initial_face

