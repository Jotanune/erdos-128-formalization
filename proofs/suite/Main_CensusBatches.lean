import Main_CensusPrice
import Main_SphericalExactExamples
import R2_Batch0
import R2_Batch1
import R2_Batch2
import R2_Batch3
import R2_Batch4
import R2_Batch5
import R2_Batch6
import R2_Batch7
open Finset R3Spectral SpectralReplay R2Census
namespace SparseHalfSuite.Census
open Regular SphericalExact
noncomputable section
set_option maxRecDepth 20000
def bank:Fin 8→Array (Graph×Primal):=![R2Batch0.cases,R2Batch1.cases,R2Batch2.cases,R2Batch3.cases,R2Batch4.cases,R2Batch5.cases,R2Batch6.cases,R2Batch7.cases]
def batchSize (b:Fin 8):Nat:=if b=0 then 244 else 243
theorem bank_checks (b:Fin 8): (bank b).size=batchSize b ∧ (bank b).all (fun a=>R2Census.bound a.1 a.2)=true:=by
  fin_cases b
  · simpa only [Bool.and_eq_true,beq_iff_eq] using R2Batch0.certificate
  · simpa only [Bool.and_eq_true,beq_iff_eq] using R2Batch1.certificate
  · simpa only [Bool.and_eq_true,beq_iff_eq] using R2Batch2.certificate
  · simpa only [Bool.and_eq_true,beq_iff_eq] using R2Batch3.certificate
  · simpa only [Bool.and_eq_true,beq_iff_eq] using R2Batch4.certificate
  · simpa only [Bool.and_eq_true,beq_iff_eq] using R2Batch5.certificate
  · simpa only [Bool.and_eq_true,beq_iff_eq] using R2Batch6.certificate
  · simpa only [Bool.and_eq_true,beq_iff_eq] using R2Batch7.certificate
theorem bank_population: (∑ b:Fin 8,(bank b).size)=1945:=by
  simp_rw [fun b=>(bank_checks b).1];decide +kernel

abbrev index:=Σ b:Fin 8, Fin (bank b).size

def graphAt (x:index):Graph:=((bank x.1)[x.2.val]).1

theorem bank_physical (x:index):value (graphAt x)≤7/100:=
  bound_real _ _ (Array.all_eq_true.mp (bank_checks x.1).2 x.2.val x.2.isLt)

def higmanIndex:index:=⟨6,⟨0,by rw [(bank_checks _).1];decide⟩⟩

theorem higman_member: graphAt higmanIndex=R2Controls.g1:=rfl

theorem higman_value:value R2Controls.g1=7/100:=by
  have diag:∀ i:Fin 100,R2Controls.g1.units[i.val]! = 1:=by decide +kernel
  have total:R2Controls.g1.units.toList.sum=100:=by decide +kernel
  have w:weight R2Controls.g1=uniform (Fin 100):=by
    funext i
    change (R2Controls.g1.units[i.val]!:ℝ)/R2Controls.g1.units.toList.sum=1/(100:ℝ)
    rw [diag i,total];norm_num
  have matrix:ReplayBounds.fullAdj R2Controls.g1=FiniteCheck.realMatrix (SphericalExact.adj R2Controls.g1 (n:=100)):=rfl
  change R4Sphere.sphereValue (ReplayBounds.fullAdj R2Controls.g1) (weight R2Controls.g1)=_
  rw [matrix,w];exact SphericalExact.higman_sims_exact.2

theorem census_maximum:IsGreatest (Set.range (fun x:index=>value (graphAt x))) (7/100):=by
  refine ⟨⟨higmanIndex,?_⟩,?_⟩
  · change value (graphAt higmanIndex)=7/100
    rw [higman_member,higman_value]
  · rintro a ⟨x,rfl⟩;exact bank_physical x
end
end SparseHalfSuite.Census
#print axioms SparseHalfSuite.Census.bank_checks
#print axioms SparseHalfSuite.Census.bank_population
#print axioms SparseHalfSuite.Census.bank_physical
#print axioms SparseHalfSuite.Census.higman_member
#print axioms SparseHalfSuite.Census.higman_value
#print axioms SparseHalfSuite.Census.census_maximum
