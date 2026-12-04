import Main_ColoredTableCoverage
import Main_ColoredMarkedOrbitData
import Main_ColoredPrimaryOrbit
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

def flagTest {n:Nat} (cols:Array Column) (pred:Fin n→Column→Bool) (k:Nat):Bool:=
  if h:k<n then match cols[k]? with
    | none=>false
    | some c=>pred ⟨k,h⟩ c
  else false

theorem flag_read {n:Nat} (cols:Array Column) (pred:Fin n→Column→Bool) (k:Fin n)
    (ok:flagTest cols pred k=true):∃ c,cols[k.val]?=some c ∧ pred k c=true:=by
  simp only [flagTest,k.isLt,dif_pos] at ok
  cases t:cols[k.val]? with
  | none=>simp [t] at ok
  | some c=>exact ⟨c,rfl,by simpa only [t] using ok⟩

theorem full_table {n:Nat} (cols:Array Column) (pred:Fin n→Column→Bool) (f:Nat→Nat→Bool) (sizes:List Nat)
    (covers:sizes.sum=n) (checks:coverBlocks (fun a b=>f a b=true) 0 sizes)
    (read:∀ a b,f a b=true→∀ j,j<b→flagTest cols pred (a+j)=true):
    ∀ k:Fin n,∃ c,cols[k.val]?=some c ∧ pred k c=true:=by
  intro k
  obtain ⟨a,b,low,hi,g⟩:=block_at _ 0 sizes checks k (Nat.zero_le _) (by simpa only [Nat.zero_add,covers] using k.isLt)
  apply flag_read
  have t:=read a b g (k.val-a) (by omega)
  simpa only [Nat.add_sub_of_le low] using t

theorem primary_table_read (cols:Array Column) (spec:plainColumns=some cols) (a b:Nat)
    (ok:primaryBlock a b=true):
    ∀ j,j<b→flagTest cols (fun k:Fin 1031=>fun c=>primaryCheck c (archive.plain k)) (a+j)=true:=by
  simp only [primaryBlock,spec] at ok
  exact (bounded_iff _ _).mp ok

theorem marked_table_read (cols:Array Column) (spec:markedColumns=some cols) (a b:Nat)
    (ok:markedAtlas.block a b=true):
    ∀ j,j<b→flagTest cols (fun k:Fin 5927=>fun c=>markedAtlas.matches c (archive.marked k)) (a+j)=true:=by
  simp only [MarkAtlas.block,spec] at ok
  exact (bounded_iff _ _).mp ok

theorem gram_table_read (g:GramAtlas) (cols:Array Column) (spec:plainColumns=some cols) (a b:Nat)
    (ok:g.block a b=true):
    ∀ j,j<b→flagTest cols (fun k:Fin 1031=>fun c=>g.matches (archive.plain k) c) (a+j)=true:=by
  simp only [GramAtlas.block,spec] at ok
  exact (bounded_iff _ _).mp ok
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.flag_read
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.full_table
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.primary_table_read
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.marked_table_read
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.gram_table_read
