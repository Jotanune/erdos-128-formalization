import Main_HitGuards
import Main_HitGeometry
open SpectralReplay Finset
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def rayTime (st : State) (dir : Vec) (hit : ℕ) (x w v : ℕ→ℝ) :=
  ((if upperHit st dir hit then w hit else 0)-x hit)/v hit

theorem active_indices (u : Array ℕ) : (List.range u.size).map (fun k=>u[k]!)=u.toList := by
  apply List.ext_getElem
  · simp
  · intro j h h';simp only [List.getElem_map,List.getElem_range,Array.getElem_toList]
    exact getElem!_pos u j (by simpa using h')

theorem endpoint_truth (g : Graph) (st next : State) (dir : Vec) (hit : ℕ) (x w v : ℕ→ℝ)
    (indices : st.active.toList.Nodup) (valid : ∀ k<st.active.size,st.active[k]! < st.f.size)
    (cap : ∀ i<st.f.size,Encloses (SpectralReplay.get g.W i) (w i))
    (position : ∀ i<st.f.size,Encloses (SpectralReplay.get st.f i) (x i))
    (velocity : ∀ k<st.active.size,Encloses (SpectralReplay.get dir k) (v st.active[k]!))
    (ok : endpoint g st dir hit=some next) :
    let τ := rayTime st dir hit x w v
    0<τ ∧ hit∈st.active.toList ∧
    ((0<v hit ∧ x hit+τ*v hit=w hit) ∨ (v hit<0 ∧ x hit+τ*v hit=0)) ∧
    (∀ i∈st.active.toList,Encloses (SpectralReplay.get next.f i) (x i+τ*v i) ∧
      (i≠hit → 0<x i+τ*v i ∧ x i+τ*v i<w i)) ∧
    (∀ i<st.f.size,i∉st.active.toList → SpectralReplay.get next.f i=SpectralReplay.get st.f i) ∧
    next.f.size=st.f.size ∧ next.active=st.active.filter (· != hit) ∧
    next.high=st.high.set! hit (upperHit st dir hit) := by
  intro τ
  obtain ⟨index,avoid,positive,pass,act,flags⟩ := passed_endpoint g st next dir hit ok
  let U := st.active
  let j := indexOfSite st hit
  have found := index_sound st hit index
  have bound : hit<st.f.size := found ▸ valid j index
  have dv := velocity j index
  rw [found] at dv
  have time := endpoint_time _ _ _ _ _ _ (position hit bound) dv (cap hit bound) avoid
  change Encloses (hitTime g st dir hit) τ ∧ x hit+τ*v hit=(if upperHit st dir hit then w hit else 0) ∧
    (upperHit st dir hit=true ↔ 0<v hit) ∧ (upperHit st dir hit=false ↔ v hit<0) at time
  have ids := active_indices U
  have checks := hit_pass_exact (List.range U.size) g.W dir (fun k=>U[k]!) hit (upperHit st dir hit)
    (hitTime g st dir hit) st.f next.f (ids ▸ indices) (fun k h=>valid k (List.mem_range.mp h)) pass
  have wall : (0<v hit ∧ x hit+τ*v hit=w hit) ∨ (v hit<0 ∧ x hit+τ*v hit=0) := by
    cases hi : upperHit st dir hit
    · exact Or.inr ⟨time.2.2.2.mp hi,by simpa [hi] using time.2.1⟩
    · exact Or.inl ⟨time.2.2.1.mp hi,by simpa [hi] using time.2.1⟩
  have member : hit∈st.active.toList := List.idxOf_lt_length_iff.mp (by simpa [indexOfSite] using index)
  refine ⟨box_positive _ time.1 positive,member,wall,fun i hi=>?_,fun i _ h=>?_,checks.1,act,flags⟩
  · obtain ⟨k,hk,eq⟩ := List.mem_map.mp (show i∈(List.range U.size).map (fun k=>U[k]!) from ids ▸ hi)
    subst i;have sz := List.mem_range.mp hk
    have read := checks.2.1 k hk
    have within := cap _ (valid k sz)
    have enc : Encloses (SpectralReplay.get next.f U[k]!) (x U[k]!+τ*v U[k]!) := by
      rw [read.1]
      by_cases same : U[k]! = hit
      · change U[k]! = hit at same
        simp only [hitBox,same,if_pos rfl,time.2.1]
        cases hi : upperHit st dir hit
        · simpa [z] using whole 0
        · exact cap _ bound
      · change U[k]! ≠ hit at same
        simpa only [hitBox,if_neg same] using sum (position _ (valid k sz)) (product time.1 (velocity k sz))
    refine ⟨enc,fun ne=>?_⟩
    have accepted := read.2 ne
    exact ⟨box_positive _ enc accepted.1,box_strict_below enc within accepted.2⟩
  · apply checks.2.2
    intro k hk eq;apply h;rw [←ids];exact List.mem_map.mpr ⟨k,hk,eq⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.active_indices
#print axioms SparseHalfSuite.ReplayBounds.endpoint_truth

