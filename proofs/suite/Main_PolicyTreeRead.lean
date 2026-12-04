import Main_PolicyTreeClock
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def packedPair (bits : Array ℕ) (idx : ℕ) := (bits[idx/64]! >>> ((idx%64)*8))%256

theorem leaf_decoder (g : Graph) (dirs : Array Vec) (bits : Array ℕ) (s : State) (idx : ℕ) (bill : ℤ)
    (ok : R2Replay.tree g dirs bits s idx 0=some bill) :
    ∃ e : ℕ,R2Replay.minLeaf g s=some e ∧ bill=((e:ℤ)*R2Replay.scale)/(4*(g.units.toList.sum:ℤ)^2) := by
  cases h : R2Replay.minLeaf g s with
  | none=>simp [R2Replay.tree,h] at ok
  | some e=>exact ⟨e,rfl,(Option.some.inj (by simpa only [R2Replay.tree,h,Bind.bind,Option.bind] using ok)).symm⟩

theorem fork_decoder (g : Graph) (dirs : Array Vec) (bits : Array ℕ) (s : State) (idx fuel : ℕ) (bill : ℤ)
    (ok : R2Replay.tree g dirs bits s idx (fuel+1)=some bill) :
    let v:=dirs[R2Replay.mask s.active]!
    let k:=packedPair bits idx
    ∃ (l r : State) (a b : ℤ),endpoint g s v (k%16)=some l ∧ endpoint g s (v.map Box.neg) (k/16)=some r ∧
      R2Replay.tree g dirs bits l (2*idx+1) fuel=some a ∧ R2Replay.tree g dirs bits r (2*idx+2) fuel=some b ∧
      bill=branchBill (forkOdds g s v (k%16) (k/16)) a b := by
  let v:=dirs[R2Replay.mask s.active]!
  let k:=packedPair bits idx
  let ta:=R2Replay.clockAt g s v (k%16)
  let tb:=R2Replay.clockAt g s (v.map Box.neg) (k/16)
  let p:=forkOdds g s v (k%16) (k/16)
  change (do
    guard (v.size==s.active.size)
    let l ← endpoint g s v (k%16)
    let r ← endpoint g s (v.map Box.neg) (k/16)
    guard (ta.lo>0 && tb.lo>0 && p.lo≥0 && p.hi≤unitScale)
    let a ← R2Replay.tree g dirs bits l (2*idx+1) fuel
    let b ← R2Replay.tree g dirs bits r (2*idx+2) fuel
    pure (branchBill p a b))=some bill at ok
  have run:=((checked_guard _ _ _).mp ok).2
  cases h : endpoint g s v (k%16) with
  | none=>simp [h] at run
  | some l=>
    cases j : endpoint g s (v.map Box.neg) (k/16) with
    | none=>simp [h,j] at run
    | some r=>
      simp only [h,j,Bind.bind,Option.bind] at run
      have pay:=((checked_guard _ _ _).mp run).2
      cases a : R2Replay.tree g dirs bits l (2*idx+1) fuel with
      | none=>simp [a] at pay
      | some x=>
        cases b : R2Replay.tree g dirs bits r (2*idx+2) fuel with
        | none=>simp [a,b] at pay
        | some y=>
          refine ⟨l,r,x,y,h,j,a,b,?_⟩
          exact (Option.some.inj (by simpa only [a,b,Bind.bind,Option.bind] using pay)).symm
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.leaf_decoder
#print axioms SparseHalfSuite.ReplayBounds.fork_decoder
