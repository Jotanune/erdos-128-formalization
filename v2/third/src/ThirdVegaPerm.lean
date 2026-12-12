import ThirdVegaRelabel
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Crown
open Vega Border Minimum PathStructure Regular DegreeReduction Cuts
noncomputable section
variable {n : ℕ}

namespace Small
set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 850000
variable {w : V S}

def Shift (f : S→S) (vac : Finset S) := ∀ i, i≠r₀ → i≠y → f i∉vac
instance (f e) : Decidable (Shift f e) := by unfold Shift;infer_instance

def turn (i : S) : S :=
  if i=x then b₁ else if i=b₁ then y else if i=y then r₀ else if i=r₀ then x else
  if i=p 2 then r₁ else if i=r₁ then q 2 else if i=q 2 then b₀ else if i=b₀ then p 2 else
  if i=p 0 then p 1 else if i=p 1 then q 1 else if i=q 1 then q 0 else if i=q 0 then p 0 else i

def back (i : S) : S :=
  if i=b₁ then x else if i=y then b₁ else if i=r₀ then y else if i=x then r₀ else
  if i=r₁ then p 2 else if i=q 2 then r₁ else if i=b₀ then q 2 else if i=p 2 then b₀ else
  if i=p 1 then p 0 else if i=q 1 then p 1 else if i=q 0 then q 1 else if i=p 0 then q 0 else i

def flip (i : S) : S :=
  if i=x then q 2 else if i=q 2 then x else if i=p 2 then g else if i=g then p 2 else
  if i=q 0 then b₀ else if i=b₀ then q 0 else if i=q 1 then r₁ else if i=r₁ then q 1 else i

theorem turn_ok : Valid turn ∅ ∧ Shift turn {r₀} := by decide +kernel
theorem back_ok : Valid back ∅ ∧ Shift back {y} := by decide +kernel
theorem flip_ok : Valid flip {y} ∧ Shift flip {y} := by decide +kernel

theorem switch (h : Weighted w) (f : S→S) {vac e : Finset S} (cert : Valid f e ∧ Shift f vac)
    (off : ∀ i∈e,w i=0) (live : ∀ i∉vac,0<w i) :
    Weighted (w ∘ f) ∧ beta (graph 0) w≤beta (graph 0) (w ∘ f) :=
  rearrange h f cert.1 off (fun i a b=>live _ (cert.2 i a b))

end Small
end
end SparseHalfSuite.Graphon.Third.Crown
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.turn_ok
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.back_ok
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.flip_ok
#print axioms SparseHalfSuite.Graphon.Third.Crown.Small.switch
