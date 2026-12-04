import Main_ColoredDualLinearAlgebra
import Main_ColoredGramSum
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

theorem price_slices (c:Primitive→ℚ) (v:Primitive→ℝ):
    priceOn allOperands c v=(c .one:ℝ)*v .one+
      ((List.finRange 28).map (fun r=>(c (.base r):ℝ)*v (.base r))).sum+
      (coordinates.map (fun p=>(c (.geo p.1 p.2):ℝ)*v (.geo p.1 p.2))).sum+
      (ordinaryAtlas.rows.map (fun p=>(c (.simple p.2):ℝ)*v (.simple p.2))).sum:=by
  simp [priceOn,allOperands,List.map_append,List.sum_append,List.map_map,Function.comp_def,add_assoc]

def restrictBase (b:Fin 28→ℚ):Primitive→ℚ
  | .base j=>b j | _=>0

def restrictGeo (c:Fin 9→Fin 9→ℚ):Primitive→ℚ
  | .geo i j=>c i j | _=>0

theorem plain_base_price (c:Fin 28→ℚ) (v:Primitive→ℝ):
    priceOn allOperands (restrictBase c) v=∑ j:Fin 28,(c j:ℝ)*v (.base j):=by
  rw [price_slices];simp [restrictBase,finite_list_price]

theorem plain_geo_price (c:Fin 9→Fin 9→ℚ) (v:Primitive→ℝ):
    priceOn allOperands (restrictGeo c) v=
      (coordinates.map (fun p=>(c p.1 p.2:ℝ)*v (.geo p.1 p.2))).sum:=by
  rw [price_slices];simp [restrictGeo]

theorem anchor_index_sum (c:Fin 6→ℚ) (v:Fin 28→ℝ):
    (∑ j:Fin 28,((if 20≤j.val ∧ j.val<26 then c ⟨(j.val-20)%6,Nat.mod_lt _ (by decide)⟩ else 0:ℚ):ℝ)*v j)=
    ∑ k:Fin 6,(c k:ℝ)*v ⟨20+k.val,by omega⟩:=by
  rw [←finite_list_price,←finite_list_price]
  simp [List.finRange]

theorem anchor_bill (v:Primitive→ℝ) (i:Fin 17) (choice:Fin 4):
    let q:=anchorQuotas (archiveCutPrice i).region.xl (archiveCutPrice i).region.xh choice
    priceOn allOperands ((Formula.anchor choice).coeff i) v=
      ∑ k:Fin 6,(anchorWeights q.1 q.2 k:ℝ)*v (.base ⟨20+k.val,by omega⟩):=by
  intro q
  let c (j:Fin 28):ℚ:=if 20≤j.val ∧ j.val<26 then anchorWeights q.1 q.2 ⟨(j.val-20)%6,Nat.mod_lt _ (by decide)⟩ else 0
  have eq:(Formula.anchor choice).coeff i=restrictBase c:=by funext p;cases p <;> rfl
  rw [eq,plain_base_price]
  exact anchor_index_sum _ _

theorem scalar_bill (v:Primitive→ℝ) (i:Fin 17) (f:ScalarRow):
    priceOn allOperands ((Formula.scalar f).coeff i) v=
      ∑ j:Fin 28,(((asScalar j).map (fun k=>scalarCoeffs (archiveCutPrice i) f k/(if j=3 then 2 else 1))).getD 0:ℚ)*v (.base j):=by
  let c (j:Fin 28):ℚ:=((asScalar j).map (fun k=>scalarCoeffs (archiveCutPrice i) f k/(if j=3 then 2 else 1))).getD 0
  have eq:(Formula.scalar f).coeff i=restrictBase c:=by funext p;cases p <;> rfl
  rw [eq,plain_base_price]

theorem product_bill (v:Primitive→ℝ) (i:Fin 17) (f:IntervalField):
    let r:=archiveCutPrice i
    let l:=boundFactor r f false
    let u:=boundFactor r f true
    let c (k h:Fin 9):ℚ:=fieldScale r f*(l (kind k)*u (kind h)+(if k=h then 0 else l (kind h)*u (kind k)))
    priceOn allOperands ((Formula.product f).coeff i) v=
      (coordinates.map (fun p=>(c p.1 p.2:ℝ)*v (.geo p.1 p.2))).sum:=by
  intro r l u c
  have eq:(Formula.product f).coeff i=restrictGeo c:=by funext p;cases p <;> rfl
  rw [eq,plain_geo_price]
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.price_slices
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.plain_base_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.plain_geo_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.anchor_index_sum
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.anchor_bill
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.scalar_bill
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.product_bill
