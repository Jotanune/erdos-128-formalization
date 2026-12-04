import Main_PolicyBankVector
import Main_PolicyTreeLaw
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def maskSites (g : Graph) (m : ℕ) := ((List.range g.units.size).filter (fun i=>m.testBit i)).toArray

def collectBank (data : R2Replay.Data) (ps : List (ℕ×Proposal)) (a : Array Vec) : Option (Array Vec) :=
  forIn (m:=Option) ps a (fun ⟨m,p⟩ row=>do
    let h ← R2Replay.dir data (R2Replay.degrees data.graph) (R2Replay.spread data (R2Replay.degrees data.graph)) (maskSites data.graph m) p
    return .yield (row.set! m h))

theorem store_property (data : R2Replay.Data) (P : ℕ→Vec→Prop) (empty : ∀ i,P i #[])
    (produce : ∀ m p h,R2Replay.dir data (R2Replay.degrees data.graph) (R2Replay.spread data (R2Replay.degrees data.graph)) (maskSites data.graph m) p=some h → P m h) (ps : List (ℕ×Proposal)) (a result : Array Vec)
    (clean : ∀ i : ℕ,P i a[i]!) (ok : collectBank data ps a=some result) : ∀ i : ℕ,P i result[i]! := by
  induction ps generalizing a with
  | nil=>have eq : a=result := Option.some.inj ok;exact eq ▸ clean
  | cons item rest ih=>
    obtain ⟨m,p⟩:=item
    let D:=R2Replay.degrees data.graph
    let L:=R2Replay.spread data D
    let U:=maskSites data.graph m
    cases how : R2Replay.dir data D L U p with
    | none=>simp only [collectBank,List.forIn_cons] at ok;change (Option.bind (R2Replay.dir data D L U p) _).bind _=some result at ok;rw [how] at ok;cases ok
    | some h=>
      have step : collectBank data rest (a.set! m h)=some result := by
        simpa only [collectBank,List.forIn_cons,D,L,U,how,Bind.bind,Option.bind,pure] using ok
      apply ih _ _ step
      intro i
      by_cases inside : i<a.size
      · have si : i<(a.set! m h).size := by simpa [Array.set!] using inside
        rw [getElem!_pos (a.set! m h) i si]
        by_cases im : i=m
        · subst m
          simpa [Array.set!,Array.getElem_setIfInBounds,inside] using produce i p h how
        · have eq : (a.set! m h)[i]?=a[i]? := by simp [Array.set!,Array.getElem?_setIfInBounds,im,Ne.symm im]
          rw [getElem?_pos (a.set! m h) i si,getElem?_pos a i inside] at eq
          rw [Option.some.inj eq];simpa only [getElem!_pos a i inside] using clean i
      · have si : ¬i<(a.set! m h).size := by simpa [Array.set!] using inside
        rw [getElem!_neg (a.set! m h) i si];exact empty i

theorem bank_property (data : R2Replay.Data) (P : ℕ→Vec→Prop) (empty : ∀ i,P i #[])
    (produce : ∀ m p h,R2Replay.dir data (R2Replay.degrees data.graph) (R2Replay.spread data (R2Replay.degrees data.graph)) (maskSites data.graph m) p=some h → P m h) (ps : List (ℕ×Proposal)) (result : Array Vec)
    (ok : R2Replay.bank data ps=some result) : ∀ i : ℕ,P i result[i]! := by
  let a : Array Vec:=Array.replicate (1 <<< data.graph.units.size) #[]
  change (do guard (R2Replay.admissible data (R2Replay.degrees data.graph));let row ← collectBank data ps a;pure row)=some result at ok
  have step:=((checked_guard _ _ _).mp ok).2
  have done : collectBank data ps a=some result := by simpa using step
  apply store_property data P empty produce ps a result _ done
  intro i
  by_cases pos : i<a.size
  · simpa [getElem!_pos a i pos,a] using empty i
  · simpa [getElem!_neg a i pos] using empty i

theorem stored_tangents (data : R2Replay.Data) (ps : List (ℕ×Proposal)) (a result : Array Vec)
    (clean : ∀ i : ℕ,ContainsTangent a[i]!) (ok : collectBank data ps a=some result) : ∀ i : ℕ,ContainsTangent result[i]! :=
  store_property data (fun _=>ContainsTangent) (fun _=>empty_tangent) (fun _ p h how=>output_has_tangent data _ _ _ p h how) ps a result clean ok

theorem bank_tangents (data : R2Replay.Data) (ps : List (ℕ×Proposal)) (result : Array Vec)
    (ok : R2Replay.bank data ps=some result) : ∀ i : ℕ,ContainsTangent result[i]! :=
  bank_property data (fun _=>ContainsTangent) (fun _=>empty_tangent) (fun _ p h how=>output_has_tangent data _ _ _ p h how) ps result ok

theorem bank_physical (data : R2Replay.Data) (ps : List (ℕ×Proposal)) (result : Array Vec) (bits : Array ℕ)
    (ok : R2Replay.bank data ps=some result) : TangentBank data.graph result bits := by
  intro s x idx fuel bill _ run
  let v:=result[R2Replay.mask s.active]!
  unfold R2Replay.tree at run
  have shape : v.size=s.active.size := beq_iff_eq.mp ((checked_guard _ _ _).mp run).1
  obtain ⟨d,read,zero⟩:=bank_tangents data ps result ok (R2Replay.mask s.active)
  exact ⟨_,resize_vector shape read,(resize_sum shape d).trans zero⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.store_property
#print axioms SparseHalfSuite.ReplayBounds.bank_property
#print axioms SparseHalfSuite.ReplayBounds.stored_tangents
#print axioms SparseHalfSuite.ReplayBounds.bank_tangents
#print axioms SparseHalfSuite.ReplayBounds.bank_physical
