import Main_ColoredCompressedWords
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

def graphKey (a:ColourSix):Nat:=64*graphMask a.2+encode 6 a.1
def keyGraph (x:Nat):ColourSix:=((x%64).testBit ∘ Fin.val,edges (x/64))

def simpleCode (a:ColourSix):Prop:=(∀ i,a.2 i i=false)∧∀ i j,a.2 i j=a.2 j i

theorem decoded_graph (a:ColourSix) (ok:simpleCode a):keyGraph (graphKey a)=a:=by
  have b:encode 6 a.1<64:=encode_lt 6 _
  have small:(graphKey a)%64=encode 6 a.1:=by unfold graphKey;omega
  have graph:(graphKey a)/64=graphMask a.2:=by unfold graphKey;omega
  apply Prod.ext
  · funext i;change ((graphKey a)%64).testBit i.val=a.1 i;rw [small,encode_at]
  · funext i j;change edges ((graphKey a)/64) i j=a.2 i j;rw [graph,graph_at _ ok.1 ok.2]

theorem simple_pull (a:ColourSix) (ok:simpleCode a) (p:Fin 6→Fin 6):simpleCode (pullLabels a p):=
  ⟨fun i=>ok.1 (p i),fun i j=>ok.2 (p i) (p j)⟩

theorem simple_archive (j:Fin 1031):simpleCode (archive.plain j):=by
  constructor
  · intro i;change edges _ i i=false;simp [edges]
  · intro i t
    change edges _ i t=edges _ t i
    by_cases eq:i=t
    · subst t;rfl
    · simp [edges,eq,Ne.symm eq,index_symm t i]

def markKey (a:MarkedSix):Nat:=64*graphKey a.1+encode 6 a.2
def keyMark (x:Nat):MarkedSix:=(keyGraph (x/64),(x%64).testBit ∘ Fin.val)

theorem decoded_mark (a:MarkedSix) (ok:simpleCode a.1):keyMark (markKey a)=a:=by
  have b:encode 6 a.2<64:=encode_lt 6 _
  have colour:(markKey a)/64=graphKey a.1:=by unfold markKey;omega
  have mask:(markKey a)%64=encode 6 a.2:=by unfold markKey;omega
  apply Prod.ext
  · change keyGraph ((markKey a)/64)=a.1;rw [colour,decoded_graph _ ok]
  · funext i;change ((markKey a)%64).testBit i.val=a.2 i;rw [mask,encode_at]

theorem count_orbits {α:Type} (t:List α) (key:α→Nat) (f:Nat→Column) (g:α→Column)
    (eq:∀ p∈t,f (key p)=g p) (n:Nat):
    histogram n (weightedWords (compressWords (t.map key)) f)=histogram n (t.flatMap g):=by
  apply histogram_ext
  intro j _
  rw [weighted_coordinate,incidence_flatMap,incidence_flatMap,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_apply,eq p hp]
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.decoded_graph
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.simple_pull
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.simple_archive
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.decoded_mark
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.count_orbits
