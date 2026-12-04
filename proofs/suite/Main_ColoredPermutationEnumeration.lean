import Main_ColoredCoverLaw
open Finset
namespace SparseHalfSuite.ColoredCuts.MaskCode

def lehmer (p:Fin 6→Fin 6):Nat:=
  ((List.finRange 6).map (fun i=>Nat.factorial (5-i.val)*
    ((List.finRange 6).filter (fun j=>i<j && p j<p i)).length)).sum

def permutationRankCheck:Bool:=bounded 720 (fun i=>lehmer (archive.mapF i)==i)

theorem permutation_ranks : permutationRankCheck=true := by native_decide

noncomputable def enumerated : Fin 720 ≃ Equiv.Perm (Fin 6):=
  let f (i:Fin 720):=archive.equiv permutations_valid i i.isLt
  have inv (i:Fin 720):lehmer (f i)=i.val:=by
    exact beq_iff_eq.mp (((bounded_iff _ _).mp permutation_ranks) i i.isLt)
  have injective:Function.Injective f:=by
    intro i j eq;apply Fin.ext
    rw [←inv i,←inv j,eq]
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨injective,by rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_fin];decide⟩)

theorem enumeration_mean (a:ColourSix) (F:ColourSix→ℝ):
    featureMean F a=(∑ p:Fin 720,F (pullLabels a (archive.mapF p)))/720:=by
  let old:=Fintype.ofInjective (fun s:Equiv.Perm (Fin 6)=>(s:Fin 6→Fin 6)) (fun _ _ h=>Equiv.ext (congrFun h))
  have inst:old=(@Equiv.instFintype (Fin 6) (Fin 6) _ _ _ _):=Subsingleton.elim _ _
  have card:@Fintype.card _ old=720:=by rw [inst,Fintype.card_perm,Fintype.card_fin];decide
  unfold featureMean symmetrize
  change (∑ p∈@Finset.univ _ old,F (pullLabels a p))/(@Fintype.card _ old:ℝ)=_
  rw [card,inst]
  norm_num only [Nat.cast_ofNat]
  apply congrArg (fun x:ℝ=>x/720)
  have sums:=(enumerated.sum_comp (fun p:Equiv.Perm (Fin 6)=>F (pullLabels a p))).symm
  change (∑ p∈@Finset.univ _ old,F (pullLabels a p))=∑ p:Fin 720,F (pullLabels a (archive.mapF p)) at sums
  rw [inst] at sums
  exact sums

end SparseHalfSuite.ColoredCuts.MaskCode
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.permutation_ranks
#print axioms SparseHalfSuite.ColoredCuts.MaskCode.enumeration_mean
