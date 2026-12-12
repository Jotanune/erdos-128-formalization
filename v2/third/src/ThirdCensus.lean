import ThirdValidate
import ThirdHead
import ThirdBranch00
import ThirdBranch01
import ThirdBranch02
import ThirdBranch03
import ThirdBranch04
import ThirdBranch05
import ThirdBranch06
import ThirdBranch07
import ThirdBranch08
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem all_walk : walk accept 12 0=true := by
  apply glue (by decide : 8 ≤ 12) head_check
  intro q h
  simp only [front,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch00
  · exact branch01
  · exact branch02
  · exact branch03
  · exact branch04
  · exact branch05
  · exact branch06
  · exact branch07
  · exact branch08
  · exact branch09
  · exact branch10
  · exact branch11
  · exact branch12
  · exact branch13
  · exact branch14
  · exact branch15
  · exact branch16
  · exact branch17
  · exact branch18
  · exact branch19
  · exact branch20
  · exact branch21
  · exact branch22
  · exact branch23
  · exact branch24
  · exact branch25
  · exact branch26
  · exact branch27
  · exact branch28
  · exact branch29
  · exact branch30
  · exact branch31
  · exact branch32
  · exact branch33
  · exact branch34

theorem classification : TwelveCensus := by
  intro E _ sy ir tf _ reg
  obtain ⟨π,q,ok,full⟩:=exhaust sy ir tf reg all_walk (empty E) (by decide)
  obtain ⟨k,σ,images⟩:=accepted (E:=pull E π) (fun _ _ h=>sy h) (fun _=>ir _) full ok
  exact ⟨k,π*σ,images⟩

end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.all_walk
#print axioms SparseHalfSuite.Graphon.Third.Census.classification
