import Rigidity_SecondCentreTable
import Rigidity_SecondCentreBlock
import Rigidity_ChvatalInduced
open Finset
namespace SparseHalfSuite.Graphon.SecondOccurrence

abbrev Site := Fin 6 ⊕ ((Bool×Bool) ⊕ Bool)
def rootIndex : Fin 6→Fin 12:=![1,0,8,10,3,7]
def endLabel (e side : Bool) : Fin 25:=if side then centralR e else centralL e
def siteLabel : Site→Fin 25
  | .inl r=>canonical (rootIndex r)
  | .inr (.inl p)=>endLabel p.1 p.2
  | .inr (.inr _)=>20
def phase (b₀ b₁ e z : Bool):=xor (if e then b₁ else b₀) z
def incidence (b₀ b₁ : Bool) : Site→Site→Bool
  | .inl r,j=>decide (rootIndex r∈pattern (siteLabel j))
  | i,.inl r=>decide (rootIndex r∈pattern (siteLabel i))
  | .inr (.inl (e,s)),.inr (.inl (f,t))=>(e==f)&&(s != t)
  | .inr (.inl (e,s)),.inr (.inr z)=>s==phase b₀ b₁ e z
  | .inr (.inr z),.inr (.inl (e,s))=>s==phase b₀ b₁ e z
  | .inr (.inr _),.inr (.inr _)=>false

def draw : Fin 12→Site:=![.inl 0,.inl 1,.inl 2,.inl 3,.inr (.inl (false,false)),.inr (.inl (false,true)),
  .inr (.inl (true,false)),.inr (.inl (true,true)),.inl 4,.inl 5,.inr (.inr false),.inr (.inr true)]
def permutation : Bool→Bool→Fin 12→Fin 12
  | false,false=>![0,5,9,7,1,11,3,4,10,6,2,8]
  | false,true=>![5,3,11,0,4,9,6,2,8,1,7,10]
  | true,false=>![5,3,10,0,4,9,6,2,8,1,7,11]
  | true,true=>![0,5,9,7,1,10,3,4,11,6,2,8]
def chart (b₀ b₁ : Bool) (i : Fin 12):=draw (permutation b₀ b₁ i)
def isChart (b₀ b₁ : Bool) : Prop:=∀ i j,j∈ChvatalModel.near i ↔ incidence b₀ b₁ (chart b₀ b₁ i) (chart b₀ b₁ j)=true
instance (b₀ b₁) : Decidable (isChart b₀ b₁) := by unfold isChart;infer_instance
theorem chart_ff : isChart false false := by decide +kernel
theorem chart_ft : isChart false true := by decide +kernel
theorem chart_tf : isChart true false := by decide +kernel
theorem chart_tt : isChart true true := by decide +kernel
theorem exact_charts (b₀ b₁ : Bool) : isChart b₀ b₁ := by
  cases b₀ <;> cases b₁
  · exact chart_ff
  · exact chart_ft
  · exact chart_tf
  · exact chart_tt
theorem distinct_pairs : ∀ e f s t,e≠f → ¬Disjoint (pattern (endLabel e s)) (pattern (endLabel f t)) := by decide +kernel
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.chart_ff
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.chart_ft
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.chart_tf
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.chart_tt
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.exact_charts
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.distinct_pairs

