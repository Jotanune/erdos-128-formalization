import Main_ColoredGramMoment
import Main_ColoredGramSum
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger PentagonGluing

noncomputable def GramSlot.square (s:GramSlot) (L:Weights) (S:Int) (a:ColourSix):ℝ:=
  directGram L s.width S (s.drawFlag a false) (s.drawFlag a true)

theorem GramSlot.square_nonnegative {I:Type} [Fintype I] [DecidableEq I] (s:GramSlot) (E:I→I→Prop) [DecidableRel E]
    (U:Finset I) (w:V I) (hw:capacities w) (L:Weights) (scale:Int):
    0≤average (sample w 6) (fun u=>s.square L scale (observation E U u)):=by
  rcases s with ⟨stage,b,n,o⟩
  cases stage with
  | noRoot=>exact physical_gram_nonnegative E U w hw 0 3 b n shape0 L scale
  | pairRoot=>exact physical_gram_nonnegative E U w hw 2 2 b n shape2 L scale
  | fourRoot=>exact physical_gram_nonnegative E U w hw 4 1 b n shape4 L scale

theorem GramSlot.moment_bill {I:Type} [Fintype I] [DecidableEq I] (s:GramSlot) (E:I→I→Prop) [DecidableRel E]
    (U:Finset I) (w:V I) (L:Weights) (scale:Int):
    (∑ i:Fin s.width,∑ j:Fin s.width,
      (integerGram (fun a b:Fin s.width=>lower L a b) i j:ℝ)*s.moment E U w i j/(scale:ℝ)^2)=
    average (sample w 6) (fun u=>s.square L scale (observation E U u)):=by
  let M (i j:Fin s.width):ℝ:=∑ k:Fin s.width,((lower L i k:ℝ)/scale)*((lower L j k:ℝ)/scale)
  have matrix (i j:Fin s.width):(integerGram (fun a b:Fin s.width=>lower L a b) i j:ℝ)/(scale:ℝ)^2=M i j:=by
    simp only [integerGram,Int.cast_sum,Int.cast_mul,M,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have term (a:ColourSix):s.square L scale a=
      ∑ i:Fin s.width,∑ j:Fin s.width,flagIndicator (s.drawFlag a false) (s.drawFlag a true) i j*M i j:=by
    rw [GramSlot.square,single_gram_price,flag_contraction]
  simp_rw [term,avg_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let F (u:Fin 6→I):=flagIndicator (s.drawFlag (observation E U u) false) (s.drawFlag (observation E U u) true) i j
  change (integerGram (fun a b:Fin s.width=>lower L a b) i j:ℝ)*average (sample w 6) F/(scale:ℝ)^2=average (sample w 6) (fun u=>F u*M i j)
  calc
    _ = M i j*average (sample w 6) F := by rw [←matrix];ring
    _ = average (sample w 6) (fun u=>M i j*F u):=(avg_scale _ _ _).symm
    _ = _ := by apply congrArg (average _);funext u;ring

theorem GramSlot.physical_payment {I:Type} [Fintype I] [DecidableEq I] (s:GramSlot) (E:I→I→Prop) [DecidableRel E]
    (sy:Symmetric E) (ir:Irreflexive E) (tf:PathStructure.TriangleFree E) (U:Finset I) (w:V I) (hw:capacities w)
    (used:s∈rawSlots) (L:Weights) (scale:Int) (cols:Fin 1031→Column) (check:∀ k,gramAtlas.matches (archive.plain k) (cols k)=true):
    let H (j:Fin 23715):ℝ:=average (typeMass (sample w 6) (archive.owner ∘ drawType E U w)) (fun k=>(incidence j (cols k):ℝ))
    0≤((s.entries L scale).map (entryValue H)).sum:=by
  intro H
  let A (i j:Fin s.width):ℝ:=(integerGram (fun a b:Fin s.width=>lower L a b) i j:ℝ)*s.moment E U w i j/(scale:ℝ)^2
  have sym:∀ i j,A i j=A j i:=by
    intro i j
    simp only [A,integer_gram_symm _ i j,s.moment_symmetric E sy ir tf U w hw used cols check i j]
  have dims:gramAtlas.factors.size=23715:=congrArg Prod.fst flag_dimensions
  have term (i j:Fin s.width):
      upperEntry i j ((integerGram (fun a b:Fin s.width=>lower L a b) i j:ℝ)*extendedField H (s.coord i j))/
        ((s.stage.divisor:ℝ)*(scale:ℝ)^2)=upperEntry i j (A i j):=by
    by_cases le:i≤j
    · have lt:s.coord i j<23715:=dims▸(s.recovers used i.isLt j.isLt le).2.2.1
      have pay:extendedField H (s.coord i j)/(s.stage.divisor:ℝ)=s.moment E U w i j:=by
        simpa only [extendedField,H,lt,dif_pos,Bool.not_false,GramSlot.moment] using
          s.expectation_port E sy ir tf U w hw used i j le false cols check
      rw [show A i j=(integerGram (fun a b:Fin s.width=>lower L a b) i j:ℝ)*
        (extendedField H (s.coord i j)/(s.stage.divisor:ℝ))/(scale:ℝ)^2 by rw [pay]]
      by_cases eq:i=j <;> by_cases order:i<j <;> simp only [upperEntry,eq,order,if_true,if_false] <;> ring
    · have ne:i≠j:=fun eq=>le (le_of_eq eq)
      simp [upperEntry,ne,lt_of_not_ge le,(not_lt_of_ge (le_of_not_ge le))]
  rw [s.entry_bill,show (∑ i:Fin s.width,∑ j:Fin s.width,upperEntry i j ((integerGram (fun a b:Fin s.width=>lower L a b) i j:ℝ)*extendedField H (s.coord i j))/((s.stage.divisor:ℝ)*(scale:ℝ)^2))=∑ i,∑ j,upperEntry i j (A i j) by simp_rw [term],upper_triangle A sym]
  change 0≤∑ i,∑ j,(integerGram (fun a b:Fin s.width=>lower L a b) i j:ℝ)*s.moment E U w i j/(scale:ℝ)^2
  rw [s.moment_bill]
  exact s.square_nonnegative E U w hw L scale

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramSlot.square_nonnegative
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramSlot.moment_bill
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramSlot.physical_payment
