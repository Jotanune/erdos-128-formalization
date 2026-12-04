import Main_ColoredMarkedNumerators
import Main_ColoredHistogramLaw
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger Finset

def MarkPrimitive:=Option MarkPrice

def markPrimitiveValue (k:MarkPrimitive) (a:MarkedSix):Int:=match k with
  | none=>20000*mu a 0
  | some price=>markedUnits price a

noncomputable def markPrimitiveField (k:MarkPrimitive) (a:MarkedSix):ℝ:=match k with
  | none=>markedU a 0
  | some price=>price.field (489/20000) a

theorem mark_primitive_cast (k:MarkPrimitive) (a:MarkedSix):
    (markPrimitiveValue k a:ℝ)/20000=markPrimitiveField k a:=by
  cases k with
  | some p=>exact marked_units_exact p a
  | none=>simp [markPrimitiveValue,markPrimitiveField,mu,markedU,flagBit_cast]

structure MarkAtlas where
  rows:List (Nat×MarkPrimitive)
  factors:Weights

def MarkAtlas.labelled (g:MarkAtlas) (a:MarkedSix):Column:=(0,20000)::g.rows.filterMap (fun (j,k)=>
  let n:=markPrimitiveValue k a
  if n=0 then none else some (j,n))

def MarkAtlas.orbit (g:MarkAtlas) (a:MarkedSix):Column:=
  (List.range 720).flatMap (fun p=>g.labelled (markedPull a (archive.mapF p)))

def MarkAtlas.normalized (g:MarkAtlas) (c:Column):Column:=c.map (fun (j,v)=>(j,atW g.factors j*v))
def MarkAtlas.matches (g:MarkAtlas) (c:Column) (a:MarkedSix):Bool:=
  histogram g.factors.size (g.normalized c)==histogram g.factors.size (g.orbit a)

theorem marked_enumeration_mean (a:MarkedSix) (f:MarkedSix→ℝ):
    markedMean f a=(∑ p:Fin 720,f (markedPull a (archive.mapF p)))/720:=by
  let old:=Fintype.ofInjective (fun s:Equiv.Perm (Fin 6)=>(s:Fin 6→Fin 6)) (fun _ _ h=>Equiv.ext (congrFun h))
  have inst:old=(@Equiv.instFintype (Fin 6) (Fin 6) _ _ _ _):=Subsingleton.elim _ _
  have card:@Fintype.card _ old=720:=by rw [inst,Fintype.card_perm,Fintype.card_fin];decide
  unfold markedMean symmetrize
  change (∑ p∈@Finset.univ _ old,f (markedPull a p))/(@Fintype.card _ old:ℝ)=_
  rw [card];norm_num only [Nat.cast_ofNat]
  apply congrArg (fun x:ℝ=>x/720)
  have sums:=(enumerated.sum_comp (fun p:Equiv.Perm (Fin 6)=>f (markedPull a p))).symm
  exact sums

theorem MarkAtlas.normalized_expectation (g:MarkAtlas) (c:Column) (a:MarkedSix) {j:Nat} (bound:j<g.factors.size)
    (ok:g.matches c a=true):
    (incidence j (g.normalized c):ℝ)/720=markedMean (fun z=>(incidence j (g.labelled z):ℝ)) a:=by
  have eq:=congrArg (fun (w:Weights)=>atW w j) (beq_iff_eq.mp ok)
  have pay:incidence j (g.normalized c)=incidence j (g.orbit a):=by
    simpa only [histogram_at _ _ bound] using eq
  rw [pay,MarkAtlas.orbit,incidence_flatMap,range_sum,marked_enumeration_mean]
  apply congrArg (fun x:ℝ=>x/720)
  push_cast
  let price (v:Nat):ℝ:=(incidence j (g.labelled (markedPull a (archive.mapF v))):ℝ)
  change (∑ p∈range 720,price p)=∑ p:Fin 720,price p.val
  exact (Fin.sum_univ_eq_sum_range price 720).symm

def MarkAtlas.block (g:MarkAtlas) (low count:Nat):Bool:=
  match markedColumns with
  | none=>false
  | some cols=>bounded count (fun j=>
      let k:=low+j
      if h:k<5927 then
        match cols[k]? with
        | none=>false
        | some col=>g.matches col (archive.marked ⟨k,h⟩)
      else false)
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.mark_primitive_cast
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.marked_enumeration_mean
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.MarkAtlas.normalized_expectation
