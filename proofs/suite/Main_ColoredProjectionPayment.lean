import Main_ColoredAuxiliaryPrices
import Main_ColoredLinearCharge
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts IntegerLedger PentagonGluing

theorem finite_owner_bill {K:Type} [Fintype K] (π:V K) (m:Nat) (own:K→Fin m) (value:Fin m→ℝ):
    (∑ j:Fin m,value j*average π (fun k=>if own k=j then (1:ℝ) else 0))=average π (fun k=>value (own k)):=by
  simp_rw [←avg_scale]
  rw [←avg_sum]
  apply congrArg (average π)
  funext k
  simp

theorem list_range_price (f:Nat→ℝ) (n:Nat):
    ((List.range n).map f).sum=∑ i:Fin n,f i.val:=by
  rw [Fin.sum_univ_eq_sum_range f n]
  induction n with
  | zero=>simp
  | succ n ih=>rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ];simp

theorem projection_payment {K:Type} [Fintype K] (π:V K) (tips:Weights) (owner:K→Fin tips.size)
    {n:Nat} (H:Fin n→ℝ) (off:Nat) (raw common:Int)
    (pricing:∀ j:Fin tips.size,extendedField H (off+j.val)/(raw:ℝ)=
        average π (fun k=>if owner k=j then (1:ℝ) else 0)):
    (((List.range tips.size).map (fun j=>Entry.mk (off+j) (atW tips j) (raw*common))).map (entryValue H)).sum=
    average π (fun k=>(atW tips (owner k):ℝ)/common):=by
  simp only [List.map_map,Function.comp_def,list_range_price]
  rw [←finite_owner_bill π tips.size owner (fun j=>(atW tips j:ℝ)/common)]
  apply Finset.sum_congr rfl
  intro j _
  rw [←pricing j]
  by_cases bound:off+j.val<n
  · simp only [entryValue,extendedField,dif_pos bound,Int.cast_mul];ring
  · simp only [entryValue,extendedField,dif_neg bound,zero_div,mul_zero]
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.finite_owner_bill
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.list_range_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projection_payment
