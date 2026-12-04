import Main_PolicyProgramData
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem fold_endpoints (xs : List Box) (a : Box) :
    (xs.foldl Box.add a).lo=a.lo+(xs.map Box.lo).sum ∧
    (xs.foldl Box.add a).hi=a.hi+(xs.map Box.hi).sum := by
  induction xs generalizing a with
  | nil=>simp
  | cons x xs ih=>simpa [Box.add,add_assoc] using ih (a.add x)

theorem sum_endpoints (a : Vec) : (sumV a).lo=(a.toList.map Box.lo).sum ∧
    (sumV a).hi=(a.toList.map Box.hi).sum := by
  obtain ⟨xs⟩:=a
  simpa [sumV,z,Box.whole,Box.raw] using fold_endpoints xs z

theorem sum_avoids_zero {v : Vec} (nonempty : 0<v.size) (pos : ∀ i : Fin v.size,0<(SpectralReplay.get v i.val).lo) :
    (sumV v).avoidZero=true := by
  apply positive_box;rw [(sum_endpoints v).1]
  have positive (x : Box) (hx : x∈v.toList) : 0<x.lo := by
    obtain ⟨i,hi,eq⟩:=List.getElem_of_mem hx
    have low:=pos ⟨i,by simpa using hi⟩
    simpa [SpectralReplay.get,show i<v.size by simpa using hi,←eq] using low
  obtain ⟨boxes⟩:=v
  cases boxes with
  | nil=>simp at nonempty
  | cons x xs=>
    have h : ∀ l : List Box,(∀ v∈l,0<v.lo) → 0≤(l.map Box.lo).sum := by
      intro l;induction l with
      | nil=>simp
      | cons y l ih=>intro all;simp only [List.map_cons,List.sum_cons];exact add_nonneg (all y (by simp)).le (ih fun z hz=>all z (by simp [hz]))
    change 0<x.lo+(xs.map Box.lo).sum
    exact add_pos_of_pos_of_nonneg (positive x (by simp)) (h xs fun z hz=>positive z (by simp [hz]))

def trialCoords (p : Proposal) (i : Fin p.trial.size) : ℝ := (p.trial[i.val]:ℝ)/scale

theorem raw_trial (p : Proposal) : VecTruth (p.trial.map Box.raw) (trialCoords p) := by
  refine ⟨by simp,?_⟩
  intro i;rw [mapped_entry _ _ _ i.isLt];exact raw _

theorem full_trial (p : Proposal) : VecTruth (trialVector p true) (trialCoords p) := raw_trial p

theorem get_pushed_last (v : Vec) (last : Box) : SpectralReplay.get (v.push last) v.size=last := by
  simp [SpectralReplay.get]

theorem get_pushed_old (v : Vec) (last : Box) (i : ℕ) (h : i<v.size) :
    SpectralReplay.get (v.push last) i=SpectralReplay.get v i := by
  have hh : i<(v.push last).size := by simp;omega
  unfold SpectralReplay.get
  rw [getElem?_pos (v.push last) i hh,getElem?_pos v i h]
  simp [Array.getElem_push,h]

theorem tangent_trial (p : Proposal) : VecTruth (trialVector p false) (anchored (trialCoords p)) := by
  let v:=p.trial.map Box.raw
  have data:=raw_trial p
  have size : v.size=p.trial.size := data.1
  refine ⟨by simp [trialVector],?_⟩
  intro k
  refine Fin.lastCases ?_ (fun i=>?_) k
  · rw [(anchored_values _).2]
    have aux : SpectralReplay.get (trialVector p false) p.trial.size=(sumV v).neg := by
      change SpectralReplay.get (v.push (sumV v).neg) p.trial.size=_
      rw [←size,get_pushed_last]
    rw [show (Fin.last p.trial.size).val=p.trial.size by rfl,aux]
    exact negated (vec_sum v _ data)
  · rw [(anchored_values _).1]
    have h : i.val<v.size := size.symm ▸ i.isLt
    change Encloses (SpectralReplay.get (v.push (sumV v).neg) i.val) (trialCoords p i)
    rw [get_pushed_old _ _ _ h];exact data.2 i
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.fold_endpoints
#print axioms SparseHalfSuite.ReplayBounds.sum_endpoints
#print axioms SparseHalfSuite.ReplayBounds.sum_avoids_zero
#print axioms SparseHalfSuite.ReplayBounds.raw_trial
#print axioms SparseHalfSuite.ReplayBounds.full_trial
#print axioms SparseHalfSuite.ReplayBounds.get_pushed_last
#print axioms SparseHalfSuite.ReplayBounds.get_pushed_old
#print axioms SparseHalfSuite.ReplayBounds.tangent_trial

