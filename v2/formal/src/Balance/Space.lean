import HostData.Plain7
import Verify.Chart

/- Fractional columns, before applying the fixed-mass selection theorem.
   All samples include coincidences, as in the main certificate. -/
namespace L128.Balance
open Erdos128 Host Host.Plain Flags
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

def plain (tf : TriangleFree G) : Chart G ∅ book7 7 := chart cover7 tf (fun _ => rfl)

variable [Fintype V]
def Two (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  ∃ A B : V → ℝ, (∀ v, 0 ≤ A v ∧ 0 ≤ B v ∧ A v+B v=w v) ∧
    (∑ v,A v)=1/2 ∧ (∑ v,B v)=1/2 ∧ energy G A+energy G B ≤ 1/16

def Three (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  ∃ A B C : V → ℝ, (∀ v, 0 ≤ A v ∧ 0 ≤ B v ∧ 0 ≤ C v ∧ A v+B v+C v=w v) ∧
    (∑ v,A v)=1/3 ∧ (∑ v,B v)=1/3 ∧ (∑ v,C v)=1/3 ∧
      energy G A+energy G B+energy G C ≤ 1/36

end
end L128.Balance
#print axioms L128.Balance.plain
