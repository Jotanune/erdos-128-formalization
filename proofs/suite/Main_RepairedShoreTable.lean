import Main_RepairedShorePrices
open Finset
namespace SparseHalfSuite.RepairedPhysical
def oldFloor : ℚ := 4484721/164738000
def correctedFloor : ℚ := 4306971/164738000

def ChargeCertificate (k : Fin 17) (b : Bool) : Prop :=
  let S:=level k
  let B:=coloredLevel k b
  admissible S B → oldFloor≤baseCost S B+crossing S B ∧
    correctedFloor≤baseCost S B+crossing S B/2+spreadQ k/4
instance (k : Fin 17) (b : Bool) : Decidable (ChargeCertificate k b) := by unfold ChargeCertificate;infer_instance

def validPairs : Finset (Fin 17 × Bool) :=
  univ.filter (fun q=>admissible (level q.1) (coloredLevel q.1 q.2))

set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem all_prices : (∀ k,MedianCertificate k ∧ ∀ b,ChargeCertificate k b) := by decide +kernel
theorem exact_shores_count : validPairs.card=18 := by decide +kernel

theorem attained_table :
    let k : Fin 17:=2
    let S:=level k
    let B:=coloredLevel k false
    siteRank 5=k ∧ S={5,6,16,17} ∧ B={16,17} ∧ admissible S B ∧ medianQ k=78/287 ∧
    spreadQ k/2=3385/329476 ∧ baseCost S B+crossing S B=oldFloor ∧
    baseCost S B+crossing S B/2+spreadQ k/4=correctedFloor := by decide +kernel

end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.all_prices
#print axioms SparseHalfSuite.RepairedPhysical.exact_shores_count
#print axioms SparseHalfSuite.RepairedPhysical.attained_table
