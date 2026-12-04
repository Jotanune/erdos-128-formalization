import Main_ColoredSmallOrbit
import Main_ColoredTableCoverage
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

def lowerHeader {n:Nat} (s:SmallAtlas n) {α:Type} (fs:List α) (m:Nat) (q:Option LowerTable):Bool:=
  match q with
  | none=>false
  | some t=>s.owner==t.owners && t.cols.size==s.owner.size && t.rowDiv.size==fs.length &&
       t.rowDiv.all (fun d=>0<d && d∣(n.factorial*23500000:Int)) && t.cols.size==m

def lowerBlock {n:Nat} (s:SmallAtlas n) (hn:0<n) {α:Type} (fs:List α) (num:α→AuxMask n→Int)
    (q:Option LowerTable) (lo len:Nat):Bool:=
  match q with
  | none=>false
  | some t=>bounded len (fun j=>smallRowCheck s hn fs num (lo+j) t)

theorem assemble_lower {n:Nat} (s:SmallAtlas n) (hn:0<n) {α:Type} (fs:List α) (num:α→AuxMask n→Int)
    (q:Option LowerTable) (ns:List Nat) (head:lowerHeader s fs ns.sum q=true)
    (all:coverBlocks (fun lo len=>lowerBlock s hn fs num q lo len=true) 0 ns):
    smallTableCheck s hn fs num q=true:=by
  cases q with
  | none=>simp [lowerHeader] at head
  | some t=>
    simp only [lowerHeader,Bool.and_eq_true,beq_iff_eq] at head
    simp only [smallTableCheck,Bool.and_eq_true,beq_iff_eq]
    refine ⟨head.1,?_⟩
    apply (bounded_iff _ _).mpr
    intro i hi
    have upto:i<0+ns.sum:=by omega
    obtain ⟨lo,len,l,r,rows⟩:=block_at _ 0 ns all i (Nat.zero_le _) upto
    have v:=(bounded_iff _ _).mp rows (i-lo) (by omega)
    simpa only [Nat.add_sub_of_le l] using v
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.assemble_lower
