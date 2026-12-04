import Main_ColoredCollectionSemantics
import Main_ColoredFlagEncoder
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts IntegerLedger

def flagAt (blk n:Nat) (u:Option (Nat×Nat)):Option (Fin n):=do
  let (r,j)←u
  if valid:r=blk ∧ j<n then return ⟨j,valid.2⟩ else none

def leftRight (k m:Nat) (r:Bool):Fin (k+m)→Fin (k+(m+m)):=
  Fin.append (Fin.castAdd (m+m)) (fun j=>Fin.natAdd k (if r then Fin.natAdd m j else Fin.castAdd m j))

theorem shared_root {k m:Nat} (a:ColourData (k+(m+m))) (right:Bool):
    cutDown (inducedColours a (leftRight k m right)) (Fin.castAdd m)=cutDown a (Fin.castAdd (m+m)):=by
  apply congrArg flagCode
  apply Prod.ext
  · funext i;simp [inducedColours,leftRight]
  · funext i j;simp [inducedColours,leftRight]

noncomputable def directGram (v:Weights) (n:Nat) (S:Int) (a b:Option (Fin n)):ℝ:=
  match a,b with
  | some i,some j=>(gramNumerator v i j:ℝ)/(S:ℝ)^2
  | _,_=>0

theorem single_gram_price (v:Weights) (n:Nat) (S:Int) (a b:Option (Fin n)):
    directGram v n S a b=
      ∑ j:Fin n,flagCoefficient (fun x y:Fin n=>lower v x y) S a j*flagCoefficient (fun x y:Fin n=>lower v x y) S b j:=by
  cases a with
  | none=>simp [directGram,flagCoefficient]
  | some i=>
    cases b with
    | none=>simp [directGram,flagCoefficient]
    | some j=>
      simp only [directGram,gram_exact v i j,integerGram,Int.cast_sum,Int.cast_mul,flagCoefficient,div_eq_mul_inv,Finset.sum_mul,inv_pow]
      apply sum_congr rfl
      intro t _
      ring

noncomputable def rawSquare (k m blk n:Nat) (s:Shape) (v:Weights) (S:Int) (a:ColourData (k+(m+m))):ℝ:=
  let f (z:Bool):=flagAt blk n (s.ownerOf k m (inducedColours a (leftRight k m z)))
  directGram v n S (f false) (f true)

theorem physical_gram_nonnegative {I:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (U:Finset I) (w:V I) (law:capacities w) (k m blk n:Nat) (s:Shape) (v:Weights) (S:Int):
    0≤average (sample w (k+(m+m))) (fun u=>rawSquare k m blk n s v S (observation E U u)):=by
  let g (j:Option (Nat×Nat)):=flagCoefficient (fun x y:Fin n=>lower v x y) S (flagAt blk n j)
  have pay:=arbitrary_flag_square E U w law k m s g
  have item (a:ColourData (k+(m+m))):rawSquare k m blk n s v S a=
      squareFlag k m (fun b=>g (s.ownerOf k m b)) a:=by
    unfold rawSquare
    rw [single_gram_price]
    rfl
  simpa only [item] using pay
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.shared_root
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.single_gram_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.physical_gram_nonnegative
