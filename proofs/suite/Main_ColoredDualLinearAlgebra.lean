import Main_ColoredPhysicalOperands
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

noncomputable def priceOn (xs:List Primitive) (c:Primitive→ℚ) (v:Primitive→ℝ):ℝ:=
  (xs.map (fun p=>(c p:ℝ)*v p)).sum

theorem price_unit (xs:List Primitive) (nd:xs.Nodup) (k:Primitive) (v:Primitive→ℝ):
    priceOn xs (fun p=>unit p k) v=(if k∈xs then v k else 0):=by
  induction xs with
  | nil=>simp [priceOn]
  | cons a xs ih=>
    rw [List.nodup_cons] at nd
    change (unit a k:ℝ)*v a+priceOn xs (fun p=>unit p k) v=_
    rw [ih nd.2]
    by_cases eq:a=k
    · subst k;simp [unit,nd.1]
    · simp [unit,eq,Ne.symm eq]

theorem price_add (xs:List Primitive) (b c:Primitive→ℚ) (v:Primitive→ℝ):
    priceOn xs (fun p=>b p+c p) v=priceOn xs b v+priceOn xs c v:=by
  induction xs with
  | nil=>simp [priceOn]
  | cons a xs ih=>
    change ((b a+c a:ℚ):ℝ)*v a+priceOn xs (fun p=>b p+c p) v=
      ((b a:ℝ)*v a+priceOn xs b v)+((c a:ℝ)*v a+priceOn xs c v)
    rw [Rat.cast_add,ih];ring

theorem price_sub (xs:List Primitive) (b c:Primitive→ℚ) (v:Primitive→ℝ):
    priceOn xs (fun p=>b p-c p) v=priceOn xs b v-priceOn xs c v:=by
  induction xs with
  | nil=>simp [priceOn]
  | cons a xs ih=>
    change ((b a-c a:ℚ):ℝ)*v a+priceOn xs (fun p=>b p-c p) v=
      ((b a:ℝ)*v a+priceOn xs b v)-((c a:ℝ)*v a+priceOn xs c v)
    rw [Rat.cast_sub,ih];ring

theorem price_scale (xs:List Primitive) (b:Primitive→ℚ) (c:ℚ) (v:Primitive→ℝ):
    priceOn xs (fun p=>c*b p) v=(c:ℝ)*priceOn xs b v:=by
  induction xs with
  | nil=>simp [priceOn]
  | cons a xs ih=>
    change ((c*b a:ℚ):ℝ)*v a+priceOn xs (fun p=>c*b p) v=(c:ℝ)*((b a:ℝ)*v a+priceOn xs b v)
    rw [Rat.cast_mul,ih];ring

theorem library_nodup:allOperands.Nodup:=operands_match.nodup_iff.mp physical_axes.1.1
theorem library_base (q:Fin 28):Primitive.base q∈allOperands:=by simp [allOperands,List.mem_finRange]

theorem fixed_bill (v:Primitive→ℝ) (i:Fin 17) (r:Fin 9):
    priceOn allOperands ((Formula.fixed r).coeff i) v=v (.base ⟨11+r.val,by omega⟩):=by
  change priceOn allOperands (fun p=>unit p (.base ⟨11+r.val,by omega⟩)) v=_
  rw [price_unit allOperands library_nodup,if_pos (library_base _)]

theorem basic_bills (v:Primitive→ℝ) (i:Fin 17):
    priceOn allOperands (Formula.largeHalf.coeff i) v=v (.base 7)-(489/5000)*v (.base 2) ∧
    priceOn allOperands (Formula.primaryHalf.coeff i) v=v (.base 26)-(489/20000)*v (.base 27):=by
  constructor
  · change priceOn allOperands (fun p=>unit p (.base 7)-(489/5000)*unit p (.base 2)) v=_
    rw [price_sub,price_scale];simp only [price_unit allOperands library_nodup,library_base,if_true];norm_num
  · change priceOn allOperands (fun p=>unit p (.base 26)-(489/20000)*unit p (.base 27)) v=_
    rw [price_sub,price_scale];simp only [price_unit allOperands library_nodup,library_base,if_true];norm_num

theorem mass_bill (v:Primitive→ℝ) (i:Fin 17) (h:Bool):
    priceOn allOperands ((Formula.mass h).coeff i) v=
       (if h then -1 else 1)*(v (.base 10)-
       ((if h then (archiveCutPrice i).region.xh else (archiveCutPrice i).region.xl):ℚ)*v (.base 9)):=by
  let b:=if h then (archiveCutPrice i).region.xh else (archiveCutPrice i).region.xl
  change priceOn allOperands (fun p=>(if h then -1 else 1)*(unit p (.base 10)-b*unit p (.base 9))) v=_
  rw [price_scale,price_sub,price_scale];simp only [price_unit allOperands library_nodup,library_base,if_true]
  cases h <;> norm_num [b]

theorem wage_bill (v:Primitive→ℝ) (i:Fin 17) (f:OrdinaryPrimitive) (available:Primitive.simple f∈allOperands):
    priceOn allOperands ((Formula.ordinary f).coeff i) v=v (.simple f):=by
  change priceOn allOperands (fun p=>unit p (.simple f)) v=_
  rw [price_unit _ library_nodup,if_pos available]

theorem wedge_bill (v:Primitive→ℝ) (i:Fin 17) (f:Wedge.WedgeRow):
    let a:=(archiveWedgeBudget i).coefficients f
    priceOn allOperands ((Formula.wedge f).coeff i) v=
      (a.1:ℝ)*v .one+(a.2.1:ℝ)*v (.simple (.wedge false))+(a.2.2:ℝ)*v (.simple (.wedge true)):=by
  intro a
  have one:Primitive.one∈allOperands:=by simp [allOperands]
  have no:Primitive.simple (.wedge false)∈allOperands:=by decide +kernel
  have yes:Primitive.simple (.wedge true)∈allOperands:=by decide +kernel
  change priceOn allOperands (fun p=>a.1*unit p .one+a.2.1*unit p (.simple (.wedge false))+a.2.2*unit p (.simple (.wedge true))) v=_
  simp only [price_add,price_scale,price_unit allOperands library_nodup,one,no,yes,if_true]
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.price_unit
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.price_add
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.price_sub
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.price_scale
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.library_nodup
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.library_base
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.fixed_bill
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.basic_bills
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.mass_bill
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.wage_bill
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.wedge_bill
