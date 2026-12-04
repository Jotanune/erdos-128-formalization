import Main_HitPass
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def indexOfSite (st : State) (hit : ℕ) := st.active.toList.idxOf hit
def hitVelocity (st : State) (dir : Vec) (hit : ℕ) := SpectralReplay.get dir (indexOfSite st hit)
def upperHit (st : State) (dir : Vec) (hit : ℕ) := decide (0<(hitVelocity st dir hit).lo)
def hitTime (g : Graph) (st : State) (dir : Vec) (hit : ℕ) :=
  let v := hitVelocity st dir hit
  let x := SpectralReplay.get st.f hit
  (if upperHit st dir hit then (SpectralReplay.get g.W hit).sub x else x.neg).div v

theorem endpoint_code (g : Graph) (st : State) (dir : Vec) (hit : ℕ) :
    endpoint g st dir hit = (do
      guard (indexOfSite st hit<st.active.size)
      guard (hitVelocity st dir hit).avoidZero
      guard (0<(hitTime g st dir hit).lo)
      let f ← hitPass (List.range st.active.size) g.W dir (fun k=>st.active[k]!) hit
        (upperHit st dir hit) (hitTime g st dir hit) st.f
      return ⟨f,st.active.filter (· != hit),st.high.set! hit (upperHit st dir hit)⟩) := by
  simp only [endpoint,indexOfSite,hitVelocity,upperHit,hitTime,decide_eq_true_eq,hitPass]
  rfl

theorem passed_endpoint (g : Graph) (st next : State) (dir : Vec) (hit : ℕ)
    (ok : endpoint g st dir hit=some next) :
    indexOfSite st hit<st.active.size ∧ (hitVelocity st dir hit).avoidZero=true ∧
    0<(hitTime g st dir hit).lo ∧
    hitPass (List.range st.active.size) g.W dir (fun k=>st.active[k]!) hit (upperHit st dir hit) (hitTime g st dir hit) st.f=some next.f ∧
    next.active=st.active.filter (· != hit) ∧ next.high=st.high.set! hit (upperHit st dir hit) := by
  rw [endpoint_code] at ok
  by_cases a : indexOfSite st hit<st.active.size
  · by_cases b : (hitVelocity st dir hit).avoidZero=true
    · by_cases c : 0<(hitTime g st dir hit).lo
      · cases d : hitPass (List.range st.active.size) g.W dir (fun k=>st.active[k]!) hit (upperHit st dir hit) (hitTime g st dir hit) st.f with
        | none=>simp [a,b,c,d,guard] at ok
        | some f=>
          have eq : (⟨f,st.active.filter (· != hit),st.high.set! hit (upperHit st dir hit)⟩:State)=next := by simpa [a,b,c,d,guard] using ok
          subst next;exact ⟨a,b,c,rfl,rfl,rfl⟩
      · simp [c,guard,a,b,failure,Option.bind] at ok
    · simp [b,guard,a,failure,Option.bind] at ok
  · simp [a,guard,failure,Option.bind] at ok

theorem index_sound (st : State) (hit : ℕ) (j : indexOfSite st hit<st.active.size) :
    st.active[indexOfSite st hit]! = hit := by
  rw [getElem!_pos st.active _ j,←Array.getElem_toList j]
  exact List.getElem_idxOf (by simpa [indexOfSite] using j)

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.endpoint_code
#print axioms SparseHalfSuite.ReplayBounds.passed_endpoint
#print axioms SparseHalfSuite.ReplayBounds.index_sound

