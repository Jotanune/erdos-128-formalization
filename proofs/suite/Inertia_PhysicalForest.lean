import Inertia_ForestCertificate
open Finset R3Spectral
namespace SparseHalfSuite.PentagonForest
open PivotCensus Deletion
noncomputable section

/-- Store a physical incidence row in the five bits used by the finite enumeration. -/
def pack (f : Fin 5→Bool) : Fin 32 :=
  ⟨(f 0).toNat+2*(f 1).toNat+4*(f 2).toNat+8*(f 3).toNat+16*(f 4).toNat,
    by have h (b : Bool) : b.toNat≤1 := by cases b <;> decide
       have := h (f 0);have := h (f 1);have := h (f 2);have := h (f 3);have := h (f 4);omega⟩

theorem pack_at : ∀ (f : Fin 5→Bool) (j : Fin 5),(pack f).val.testBit j.val = f j := by decide

variable {I : Type} [Fintype I] [DecidableEq I]

def actualMasks (E : (I×Fin 5)→(I×Fin 5)→Bool) (R : Rooting I) (i : I) (a : Fin 5) :=
  pack (fun b=>E (R.parent i,a) (i,b))

def binaryGraph (E : (I×Fin 5)→(I×Fin 5)→Bool) (u v : I×Fin 5) : ℝ := if E u v then 1 else 0

omit [Fintype I] [DecidableEq I] in
theorem physical_interface (R : Rooting I) (E : (I×Fin 5)→(I×Fin 5)→Bool)
    (sy : ∀ i j,E i j=E j i) (tf : ∀ u v z,E u v=true → E v z=true → E z u=true → False)
    (pent : ∀ i (a : Fin 5),E (i,a) (i,a+1)=true) (i : I) :
    IndependentInterface (actualMasks E R i) := by
  constructor
  · intro a b;unfold actualMasks;rw [pack_at,pack_at]
    rintro ⟨first,second⟩
    exact tf _ _ _ first (pent i b) ((sy _ _).trans second)
  · intro a b;unfold actualMasks;rw [pack_at,pack_at]
    rintro ⟨first,second⟩
    exact tf _ _ _ (pent (R.parent i) a) second ((sy _ _).trans first)

omit [Fintype I] in theorem physical_wires (E : (I×Fin 5)→(I×Fin 5)→Bool) (R : Rooting I) (sy : ∀ i j,E i j=E j i)
    (core : ∀ i s t,binaryGraph E (i,s) (i,t)≤modelKernel s t)
    (near : ∀ i j s t,i≠j → E (i,s) (j,t)=true → R.parent i=j ∨ R.parent j=i) :
    ∀ u v,binaryGraph E u v≤combined R (actualMasks E R) u v := by
  rintro ⟨i,s⟩ ⟨j,t⟩
  let m := actualMasks E R
  have wire_non (u v : I×Fin 5) : 0≤wire R m u v := by
    unfold wire entry;split_ifs <;> norm_num
  have enc (a b : Fin 5) (k : I) : (entry (m k) a b:ℝ)=binaryGraph E (R.parent k,a) (k,b) := by
    dsimp only [m,entry,actualMasks];rw [pack_at];cases e : E (R.parent k,a) (k,b) <;> simp [e,binaryGraph]
  change _≤fiberKernel (i,s) (j,t)+wire R m (i,s) (j,t)+wire R m (j,t) (i,s)
  by_cases eq : i=j
  · subst j;rw [show fiberKernel (i,s) (i,t)=modelKernel s t by simp [fiberKernel]]
    linarith only [core i s t,wire_non (i,s) (i,t),wire_non (i,t) (i,s)]
  · rw [show fiberKernel (i,s) (j,t)=0 by simp [fiberKernel,eq],zero_add]
    cases h : E (i,s) (j,t) with
    | false => simp [binaryGraph,h];exact add_nonneg (wire_non _ _) (wire_non _ _)
    | true =>
      rcases near i j s t eq h with a|a
      · have rev : E (j,t) (i,s)=true := (sy _ _).trans h
        have cost : wire R m (j,t) (i,s)=1 := by simp [wire,enc,a,Ne.symm eq,binaryGraph,rev]
        rw [cost];simp [binaryGraph,h];exact wire_non _ _
      · have cost : wire R m (i,s) (j,t)=1 := by simp [wire,enc,a,eq,binaryGraph,h]
        rw [cost];simp [binaryGraph,h];exact wire_non _ _

theorem physical_forest (R : Rooting I) (E : (I×Fin 5)→(I×Fin 5)→Bool) (p : V I) (hp : capacities p)
    (sy : ∀ i j,E i j=E j i) (tf : ∀ u v z,E u v=true → E v z=true → E z u=true → False)
    (pent : ∀ i (a : Fin 5),E (i,a) (i,a+1)=true)
    (core : ∀ i s t,binaryGraph E (i,s) (i,t)≤modelKernel s t)
    (near : ∀ i j s t,i≠j → E (i,s) (j,t)=true → R.parent i=j ∨ R.parent j=i)
    (top : ∀ i,p i≤p (R.root i)) :
    let w (v : I×Fin 5) := p v.1/5
    ∃ f : Fin 5→Bool→V (I×Fin 5),(∀ k t,f k t∈halves w) ∧
      (∀ v,(∑ k,(f k false v+f k true v))/10=w v/2) ∧
      (∑ k,(energy (binaryGraph E) (f k false)+energy (binaryGraph E) (f k true)))/10≤1/50 ∧ beta (binaryGraph E) w≤1/50 :=
  centered_pentagon_forest R (actualMasks E R) hp top (fun i _=>physical_interface R E sy tf pent i)
    (binaryGraph E) (physical_wires E R sy core near)
end
end SparseHalfSuite.PentagonForest
#print axioms SparseHalfSuite.PentagonForest.pack_at
#print axioms SparseHalfSuite.PentagonForest.physical_interface
#print axioms SparseHalfSuite.PentagonForest.physical_wires
#print axioms SparseHalfSuite.PentagonForest.physical_forest

