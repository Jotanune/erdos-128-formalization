import Main_ColoredGeoMoments
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum
noncomputable section

/-- Both colours are passed as membership in the small shore. The integer
value is twice the single-edge-normalized observable. -/
def pairNumerator (k : PairKind) (first second edge : Bool) : ℕ:=
  match k with
  | .one=>2
  | .mass=>if first then 2 else 0
  | .xx=>if first && second then 2 else 0
  | .yy=>if !first && !second then 2 else 0
  | .xy=>if first != second then 1 else 0
  | .internal=>if edge && first==second then 1 else 0
  | .large=>if edge && !first && !second then 1 else 0
  | .crossing=>if edge && first != second then 1 else 0
  | .total=>if edge then 1 else 0

def pairTag (first second edge : Bool) : ℕ:=2*(first.toNat+second.toNat)+edge.toNat
variable {I : Type} [Fintype I] [DecidableEq I]
theorem pair_numerator_exact (E : I→I→Prop) [DecidableRel E] (S : Finset I) (k : PairKind) (p : I×I) :
    (pairNumerator k (decide (p.1∈S)) (decide (p.2∈S)) (decide (E p.1 p.2)):ℝ)=
      2*geoSample (matrixOf E) S k p := by
  cases k <;> by_cases a : p.1∈S <;> by_cases b : p.2∈S <;> by_cases e : E p.1 p.2 <;>
    norm_num [pairNumerator,geoSample,pairSame,markShore,markTwo,matrixOf,mem_compl,a,b,e]

def pairClass (E : I→I→Prop) [DecidableRel E] (S : Finset I) (c : ℕ) (p : I×I):ℝ:=
  if pairTag (decide (p.1∈S)) (decide (p.2∈S)) (decide (E p.1 p.2))=c then 1 else 0

def labelledProduct (k l : PairKind) (c : ℕ) (col : Fin 6→Bool) (adj : Fin 6→Fin 6→Bool) : ℕ:=
  if pairTag (col 4) (col 5) (adj 4 5)=c then
    pairNumerator k (col 0) (col 1) (adj 0 1)*pairNumerator l (col 2) (col 3) (adj 2 3) else 0

theorem product_numerator_exact (E : I→I→Prop) [DecidableRel E] (S : Finset I) (k l : PairKind) (c : ℕ) (u : Fin 6→I) :
    (labelledProduct k l c (fun i=>decide (u i∈S)) (fun i j=>decide (E (u i) (u j))):ℝ)/4=
      geoSample (matrixOf E) S k (u 0,u 1)*geoSample (matrixOf E) S l (u 2,u 3)*pairClass E S c (u 4,u 5) := by
  unfold labelledProduct pairClass
  split
  · next yes=>
    simp only [yes,if_true,mul_one,Nat.cast_mul]
    rw [pair_numerator_exact E S k (u 0,u 1),pair_numerator_exact E S l (u 2,u 3)]
    ring
  · next no=>simp [no]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.pair_numerator_exact
#print axioms SparseHalfSuite.ColoredCuts.product_numerator_exact
