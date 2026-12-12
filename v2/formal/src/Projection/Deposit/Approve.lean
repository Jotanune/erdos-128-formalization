import Projection.Deposit.Decision

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

open Universal Universal.Price Curve.Reserve
namespace Rooted
variable {s : Chart} [Fintype V] {r : ℕ→V} (h : Rooted s G w r)
include h

theorem primary (b : Bool) (hu : 0≤u0 s G w r b) :
    AllValid (field s G w r) (universal (s.axis b)) := by
  have he:0≤value (field s G w r) (s.axis b).u :=
    (h.attached b hu).y.symm ▸ hu
  apply AllValid.append
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact simple_valid (by rw [value_one];norm_num)
    · exact simple_valid he
  intro t ht
  obtain ⟨i,hi,ht⟩:=List.mem_flatMap.mp ht
  have hk:i<4:=List.mem_range.mp hi
  have ha : value (field s G w r) (X (i+1))=tot s G w r (i+1) := by
    simp [value_X,field,show i+1<20 by omega]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · apply simple_valid
    rw [value_mul,ha]
    exact mul_nonneg he (h.weight _).1
  · apply simple_valid
    rw [value_mul,value_sub,value_one,ha]
    exact mul_nonneg he (sub_nonneg.mpr (h.weight _).2)

theorem signs (hs : s.sc=true) : AllValid (field s G w r) (tests s) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|hu
  · exact simple_valid (h.recognize hs true).outward
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hu
  apply simple_valid
  exact (List.mem_append.mp hi).elim ((h.recognize hs true).allowed i)
    ((h.recognize hs false).allowed i)

theorem reserve (hs : s.sc=true) (b : Bool) (hu : 0≤u0 s G w r b) :
    AllValid (field s G w r) (reserved s.weak (s.axis b) (s.face b)) := by
  have H:=h.attached b hu
  have Z:=h.recognize hs b
  intro t ht
  simp only [reserved,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact H.priceD le_rfl
  · exact H.priceI (by split <;> norm_num)
  · exact H.ratioD le_rfl
  · exact H.ratioI (by split <;> norm_num)
  · exact H.retained Z.mark Z.v false
  · exact H.retained Z.mark Z.v true
  · exact H.schur Z.mark Z.v Z.c true
  · exact H.schur Z.mark Z.v Z.c false
  · exact H.leftover (by split <;> norm_num)
  · exact H.quota Z.mark Z.v Z.c true (by split <;> norm_num)
  · exact H.quota Z.mark Z.v Z.c false (by split <;> norm_num)

end Rooted

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.primary
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.signs
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.reserve
