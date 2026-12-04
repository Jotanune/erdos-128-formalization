import Main_ColoredOriginalGrams00
import Main_ColoredOriginalGrams04
import Main_ColoredOriginalGrams08
import Main_ColoredOriginalGrams12
import Main_ColoredOriginalGrams16
import Main_ColoredAllGramPrices
import Main_ColoredGramPayment
import Main_ColoredFrozenContext
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger PentagonGluing

theorem packed_original (i:Fin 17):checkedGrams (archivedPacket i).grams=true:=by
  fin_cases i
  · exact original_grams_00.1
  · exact original_grams_00.2.1
  · exact original_grams_00.2.2.1
  · exact original_grams_00.2.2.2
  · exact original_grams_04.1
  · exact original_grams_04.2.1
  · exact original_grams_04.2.2.1
  · exact original_grams_04.2.2.2
  · exact original_grams_08.1
  · exact original_grams_08.2.1
  · exact original_grams_08.2.2.1
  · exact original_grams_08.2.2.2
  · exact original_grams_12.1
  · exact original_grams_12.2.1
  · exact original_grams_12.2.2.1
  · exact original_grams_12.2.2.2
  · exact original_grams_16

theorem matching_entry {α β:Type} (xs:List α) (ys:List β) (f:α→β→Bool) (same:xs.length=ys.length)
    (all:(xs.zip ys).all (fun (a,b)=>f a b)=true) (y:β) (present:y∈ys):∃ a∈xs,f a y=true:=by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp_all
  | cons a xs ih=>
    cases ys with
    | nil=>contradiction
    | cons b ys=>
      simp only [List.length_cons,Nat.succ.injEq] at same
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at all
      rcases List.mem_cons.mp present with eq|tail
      · subst b;exact ⟨a,by simp,all.1⟩
      · obtain ⟨z,hz,hf⟩:=ih ys same all.2 tail;exact ⟨z,by simp [hz],hf⟩

theorem total_nonnegative {α:Type} (xs:List α) (f:α→ℝ) (non:∀ x∈xs,0≤f x):0≤(xs.map f).sum:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    exact add_nonneg (non x (by simp)) (ih (fun t ht=>non t (by simp [ht])))

theorem CutInstance.gram_payment {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
    {U:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17} (h:CutInstance i E U w x z L) (orig:Array Column)
    (read:plainColumns=some orig) (u:Int) (uPos:0<u) (a b:Weights) (shape:a.size=23715)
    (ok:collectGrams (archivedPacket i).grams u a=some b):
    let H (j:Fin 23715):ℝ:=average (typeMass (sample w 6) (archive.owner ∘ drawType E U w))
                             (fun k:Fin 1031=>(incidence j (orig[k.val]?.getD []):ℝ))
    b.size=23715 ∧ ledgerValue H u a≤ledgerValue H u b:=by
  intro H
  obtain ⟨len,delta⟩:=gram_account H uPos _ a b shape ok
  refine ⟨len,?_⟩
  rw [delta]
  apply le_add_of_nonneg_right
  apply total_nonnegative
  intro line used
  have raw:=packed_original i
  simp only [checkedGrams,Bool.and_eq_true,beq_iff_eq] at raw
  obtain ⟨s,hs,valid⟩:=matching_entry rawSlots _ GramSlot.check raw.1 raw.2 line used
  obtain ⟨scale,M,_,readLine⟩:=s.original_entries line valid
  rw [readLine,Option.getD_some]
  apply s.physical_payment E h.symmetry h.loopless h.triangleFree U w h.probability hs M scale
  intro k
  obtain ⟨col,entry,check⟩:=all_gram_prices orig read k
  simpa only [entry,Option.getD_some] using check

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.packed_original
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.matching_entry
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.total_nonnegative
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.gram_payment
