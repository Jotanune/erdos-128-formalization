import Main_CenteredCensusBatch000
import Main_CenteredCensusBatch001
import Main_CenteredCensusBatch002
import Main_CenteredCensusBatch003
import Main_CenteredCensusBatch004
import Main_CenteredCensusBatch005
import Main_CenteredCensusBatch006
import Main_CenteredCensusBatch007
import Main_CenteredCensusBatch008
import Main_CenteredCensusBatch009
import Main_CenteredCensusBatch010
import Main_CenteredCensusBatch011
import Main_CenteredCensusBatch012
import Main_CenteredCensusBatch013
import Main_CenteredCensusBatch014
import Main_CenteredCensusBatch015
import Main_CenteredCensusBatch016
import Main_CenteredCensusPrice
import Main_CenteredCensusHundred
open Finset R3Spectral
namespace SparseHalfSuite.CenteredCensus
open ReplayBounds FiniteCheck Regular
noncomputable section
def bank : Fin 17 → Array Witness := ![SparseHalfSuite.CenteredCensus.Batch0.book,SparseHalfSuite.CenteredCensus.Batch1.book,SparseHalfSuite.CenteredCensus.Batch2.book,SparseHalfSuite.CenteredCensus.Batch3.book,SparseHalfSuite.CenteredCensus.Batch4.book,SparseHalfSuite.CenteredCensus.Batch5.book,SparseHalfSuite.CenteredCensus.Batch6.book,SparseHalfSuite.CenteredCensus.Batch7.book,SparseHalfSuite.CenteredCensus.Batch8.book,SparseHalfSuite.CenteredCensus.Batch9.book,SparseHalfSuite.CenteredCensus.Batch10.book,SparseHalfSuite.CenteredCensus.Batch11.book,SparseHalfSuite.CenteredCensus.Batch12.book,SparseHalfSuite.CenteredCensus.Batch13.book,SparseHalfSuite.CenteredCensus.Batch14.book,SparseHalfSuite.CenteredCensus.Batch15.book,SparseHalfSuite.CenteredCensus.Batch16.book]
def batchSize : Fin 17 → Nat := ![1,4,4,3,150,150,150,150,150,150,150,114,105,83,150,133,56]
theorem bank_checked (b : Fin 17) : (bank b).size=batchSize b ∧ (bank b).all (fun c=>decide (IntegerChecks c))=true := by
  fin_cases b
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch0.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch1.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch2.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch3.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch4.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch5.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch6.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch7.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch8.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch9.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch10.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch11.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch12.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch13.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch14.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch15.accepted
  · simpa only [Bool.and_eq_true,beq_iff_eq] using SparseHalfSuite.CenteredCensus.Batch16.accepted
theorem population : (∑ b:Fin 17,(bank b).size)=1703 := by
  simp_rw [fun b=>(bank_checked b).1];decide +kernel
abbrev Case := Σ b : Fin 17,Fin (bank b).size
def recordAt (x:Case) : Witness := (bank x.1)[x.2.val]
def physicalValue (c:Witness) : ℝ := centeredValue (fullAdj c.graph) (Census.weight c.graph)
theorem bank_strict (x:Case) : physicalValue (recordAt x)<7/100 :=
  physical_bound _ (of_decide_eq_true (Array.all_eq_true.mp (bank_checked x.1).2 x.2.val x.2.isLt))
theorem bank_degree_band (x:Case) (i:Sites (recordAt x)) :
    2/25≤row (fullAdj (recordAt x).graph) (Census.weight (recordAt x).graph) i ∧
    row (fullAdj (recordAt x).graph) (Census.weight (recordAt x).graph) i≤919/2500 :=
  physical_degree_band _ (of_decide_eq_true (Array.all_eq_true.mp (bank_checked x.1).2 x.2.val x.2.isLt)) i
theorem enlarged_maximum :
    IsGreatest (insert (centeredValue (realMatrix (SphericalExact.adj R2Controls.g1 (n:=100)))
        (uniform (Fin 100))) (Set.range (fun x:Case=>physicalValue (recordAt x)))) (7/100) := by
  rw [higman_sims_centered];refine ⟨Set.mem_insert _ _,?_⟩
  rintro a (rfl|⟨x,rfl⟩)
  · exact le_rfl
  · exact (bank_strict x).le
end
end SparseHalfSuite.CenteredCensus
#print axioms SparseHalfSuite.CenteredCensus.bank_checked
#print axioms SparseHalfSuite.CenteredCensus.population
#print axioms SparseHalfSuite.CenteredCensus.bank_strict
#print axioms SparseHalfSuite.CenteredCensus.bank_degree_band
#print axioms SparseHalfSuite.CenteredCensus.enlarged_maximum
