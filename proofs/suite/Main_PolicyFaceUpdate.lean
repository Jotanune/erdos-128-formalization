import Main_PolicyFaceState
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem flag_update (a : Array Bool) (k i : ℕ) (b : Bool) (hi : i<a.size) :
    ((a.set! k b)[i]!)=(if i=k then b else a[i]!) := by
  have bound : i<(a.set! k b).size := by simpa [Array.set!] using hi
  rw [getElem!_pos (a.set! k b) i bound,getElem!_pos a i hi]
  by_cases same : i=k
  · subst i;simp [Array.set!,Array.getElem_setIfInBounds,hi]
  · rw [if_neg same]
    have eq : (a.set! k b)[i]?=a[i]? := by simp [Array.set!,Array.getElem?_setIfInBounds,same,Ne.symm same]
    rw [getElem?_pos (a.set! k b) i bound,getElem?_pos a i hi] at eq
    exact Option.some.inj eq

theorem face_endpoint (g : Graph) (s next : State) (dir : Vec) (hit : ℕ) (x v : ℕ→ℝ)
    (mass : g.units.toList.sum≠0) (state : FaceState g s x)
    (velocity : ∀ k<s.active.size,Encloses (SpectralReplay.get dir k) (v s.active[k]!))
    (inactive : ∀ i<g.units.size,i∉s.active.toList → v i=0)
    (tangent : (∑ i : Fin g.units.size,v i.val)=0) (ok : endpoint g s dir hit=some next) :
    let τ:=rayTime s dir hit x (vertexWeight g) v
    0<τ ∧ FaceState g next (fun i=>x i+τ*v i) := by
  intro τ
  have valid (k : ℕ) (h : k<s.active.size) : s.active[k]!<s.f.size := by
    rw [state.size,getElem!_pos s.active k h]
    exact state.indices _ (List.getElem_mem (l:=s.active.toList) (by simpa using h))
  have caps (i : ℕ) (h : i<s.f.size) := graph_weight_read g mass i (state.size ▸ h)
  obtain ⟨pos,mem,land,active,old,len,sites,flags⟩:=endpoint_truth g s next dir hit x (vertexWeight g) v state.distinct valid caps (fun i h=>state.enclosed i (state.size ▸ h)) velocity ok
  have hf:=state.indices hit mem
  have hitFlag : x hit+τ*v hit=if upperHit s dir hit then vertexWeight g hit else 0 := by
    have non : v hit≠0 := land.elim (fun h=>h.1.ne') (fun h=>h.1.ne)
    change x hit+((if upperHit s dir hit then vertexWeight g hit else 0)-x hit)/v hit*v hit=_
    field_simp
  have member (i : ℕ) : i∈next.active.toList ↔ i∈s.active.toList ∧ i≠hit := by rw [sites];simp
  have flag (i : ℕ) (h : i<g.units.size) : (next.high[i]!)=if i=hit then upperHit s dir hit else s.high[i]! := by
    rw [flags];exact flag_update _ _ _ _ (state.flags.symm ▸ h)
  refine ⟨pos,len.trans state.size,?_,?_,fun i hi=>state.indices i ((member i).mp hi).1,?_,?_,?_,?_⟩
  · rw [flags];simpa [Array.set!] using state.flags
  · rw [sites,Array.toList_filter];exact state.distinct.filter _
  · intro i h
    by_cases prior : i∈s.active.toList
    · exact (active i prior).1
    · rw [inactive i h prior,mul_zero,add_zero,old i (state.size.symm ▸ h) prior];exact state.enclosed _ h
  · intro i h
    obtain ⟨prior,ne⟩:=(member i).mp h
    refine ⟨((active i prior).2 ne).1,((active i prior).2 ne).2,?_⟩
    rw [flag i (state.indices i prior),if_neg ne];exact (state.free i prior).2.2
  · intro i hi gone
    rw [flag i hi]
    by_cases same : i=hit
    · subst i;simpa using hitFlag
    · have before : i∉s.active.toList := fun hp=>gone ((member i).mpr ⟨hp,same⟩)
      simp [same,inactive i hi before,state.fixed i hi before]
  · simp only [sum_add_distrib,←mul_sum,state.quota,tangent,mul_zero,add_zero]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.flag_update
#print axioms SparseHalfSuite.ReplayBounds.face_endpoint

