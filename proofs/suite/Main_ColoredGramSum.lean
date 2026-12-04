import Main_ColoredGramLocations
import Main_ColoredPrimaryFieldLaw
import Main_ColoredLinearCharge
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

theorem finite_list_price {n:Nat} (f:Fin n→ℝ):
    ((List.finRange n).map f).sum=∑ i,f i:=by
  rw [←List.sum_toFinset f (List.nodup_finRange n)]
  have all:(List.finRange n).toFinset=Finset.univ:=by ext i;simp [List.mem_finRange]
  rw [all]

theorem sum_flat_price {α β:Type} (xs:List α) (f:α→List β) (g:β→ℝ):
    ((xs.flatMap f).map g).sum=(xs.map (fun x=>((f x).map g).sum)).sum:=by
  induction xs with
  | nil=>rfl
  | cons a t ih=>simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem filtered_price {α:Type} (xs:List α) (p:α→Bool) (f:α→ℝ):
    ((xs.filter p).map f).sum=(xs.map (fun x=>if p x then f x else 0)).sum:=by
  induction xs with
  | nil=>rfl
  | cons a t ih=>cases h:p a <;> simp [h,ih]

theorem upper_price {n:Nat} (g:Fin n→Fin n→ℝ):
    ((upperCoordinates n).map (fun p=>g p.1 p.2)).sum=∑ i,∑ j,if i≤j then g i j else 0:=by
  simp only [upperCoordinates,sum_flat_price,List.map_map,Function.comp_def,filtered_price,finite_list_price,decide_eq_true_eq]

theorem GramSlot.entry_bill (s:GramSlot) (L:Weights) (S:Int) {n:Nat} (H:Fin n→ℝ):
    ((s.entries L S).map (entryValue H)).sum =
    ∑ i:Fin s.width,∑ j:Fin s.width,upperEntry i j
      (((integerGram (fun a b:Fin s.width=>lower L a b) i j:ℤ):ℝ)*extendedField H (s.coord i j))/
        ((s.stage.divisor:ℝ)*(S:ℝ)^2):=by
  simp only [GramSlot.entries,List.map_reverse,List.sum_reverse,List.map_map,Function.comp_def]
  let score (i j:Fin s.width):ℝ:=entryValue H ⟨s.coord i j,if i=j then gramNumerator L i j else 2*gramNumerator L i j,
    s.stage.divisor*S*S⟩
  change ((upperCoordinates s.width).map (fun p=>score p.1 p.2)).sum=_
  rw [upper_price score]
  dsimp only [score]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases same:i=j
  · subst j
    by_cases h:s.coord i i<n
    · simp [upperEntry,entryValue,extendedField,h,gram_exact,pow_two];ring
    · simp [upperEntry,entryValue,extendedField,h]
  · by_cases order:i<j
    · have le:i≤j:=order.le
      by_cases h:s.coord i j<n
      · simp [upperEntry,entryValue,extendedField,h,same,order,le,gram_exact,pow_two];ring
      · simp [upperEntry,entryValue,extendedField,h,same,order,le]
    · have rev:¬i≤j:=fun le=>same (le_antisymm le (not_lt.mp order))
      simp [upperEntry,same,order,rev]
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.finite_list_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.sum_flat_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.filtered_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.upper_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramSlot.entry_bill
