import Main_PolicyBankFold
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def CanonicalSites (g : Graph) (U : Array ℕ) := ∃ P : ℕ→Bool,U.toList=(List.range g.units.size).filter P

theorem canonical_initial (g : Graph) : CanonicalSites g (initial g).active := by
  exact ⟨fun _=>true,by simp [initial]⟩

theorem canonical_endpoint (g : Graph) (s t : State) (v : Vec) (i : ℕ)
    (can : CanonicalSites g s.active) (ok : endpoint g s v i=some t) : CanonicalSites g t.active := by
  obtain ⟨P,source⟩:=can
  have act:=(passed_endpoint g s t v i ok).2.2.2.2.1
  unfold CanonicalSites;rw [act,Array.toList_filter,source,List.filter_filter]
  exact ⟨_,rfl⟩

theorem singleton_bit (i j : ℕ) : ((1:ℕ) <<< i).testBit j=decide (i=j) := by
  rw [Nat.shiftLeft_eq,Nat.one_mul]
  by_cases same : i=j
  · subst j;simp
  · simp [Nat.testBit_two_pow_of_ne (Ne.symm same),same]

theorem mask_membership (U : Array ℕ) (j : ℕ) : (R2Replay.mask U).testBit j=true ↔ j∈U.toList := by
  have fold (l : List ℕ) (v : ℕ) : (l.foldl (fun (m : ℕ) i=>m ||| (1 <<< i)) v).testBit j=true ↔ v.testBit j=true ∨ j∈l := by
    induction l generalizing v with
    | nil=>simp
    | cons i l ih=>
      rw [List.foldl_cons,ih,Nat.testBit_or,singleton_bit]
      simp only [Bool.or_eq_true,decide_eq_true_eq,List.mem_cons]
      tauto
  obtain ⟨l⟩:=U
  simpa [R2Replay.mask] using fold l 0

theorem decode_mask (g : Graph) (U : Array ℕ) (can : CanonicalSites g U) :
    maskSites g (R2Replay.mask U)=U := by
  obtain ⟨P,source⟩:=can
  apply Array.toList_inj.mp
  simp only [maskSites,List.toList_toArray];rw [source]
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [mask_membership,source,List.mem_filter];simp only [hi,true_and]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.canonical_initial
#print axioms SparseHalfSuite.ReplayBounds.canonical_endpoint
#print axioms SparseHalfSuite.ReplayBounds.singleton_bit
#print axioms SparseHalfSuite.ReplayBounds.mask_membership
#print axioms SparseHalfSuite.ReplayBounds.decode_mask
