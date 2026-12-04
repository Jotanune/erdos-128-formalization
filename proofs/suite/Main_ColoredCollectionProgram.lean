import Main_ColoredIntegerLedger
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

/-- Each slot in an instruction is a signed integer numerator, with the original
scalar multiplier, component weight and archived row divisor kept separate. -/
structure Entry where
  coordinate : Nat
  numerator : Int
  denominator : Int
deriving Inhabited,Repr

def scaled (u:Int) (e:Entry):Option Int:=
  if 0<e.denominator ∧ e.denominator∣u then some (e.numerator*(u/e.denominator)) else none

theorem scaled_value {u q:Int} {e:Entry} (h:scaled u e=some q) (hu:0<u):
    (q:ℝ)/u=(e.numerator:ℝ)/e.denominator:=by
  simp only [scaled] at h
  split at h
  next ok=>
    injection h with hq
    subst q
    apply (div_eq_div_iff (by exact_mod_cast hu.ne') (by exact_mod_cast ok.1.ne')).mpr
    have d: u/e.denominator*e.denominator=u:=Int.ediv_mul_cancel ok.2
    exact_mod_cast (show e.numerator*(u/e.denominator)*e.denominator=e.numerator*u by rw [mul_assoc,d])
  next=>contradiction

def collectEntries (u:Int) (es:List Entry) (initial:Weights):Option Weights:=
  es.foldlM (fun a e=>do
    guard (e.coordinate<a.size)
    let v←scaled u e
    pure (a.modify e.coordinate (·+v))) initial

def applyLinear (offset multiplierDen primitiveDen:Int) (recipeNum recipeDen:Int) (flags:Column):Option (List Entry):=do
  guard (0≤offset ∧ 0<multiplierDen ∧ 0<primitiveDen ∧ 0<recipeDen)
  flags.mapM (fun (t,w)=>do
    guard (0≤w)
    pure ⟨offset.toNat+t,w*recipeNum,multiplierDen*primitiveDen*recipeDen⟩)

def tri (i:Nat):Nat:=i*(i+1)/2

def lower (v:Weights) (i j:Nat):Int:=if j ≤ i then v[tri i+j]?.getD 0 else 0

def gramNumerator (v:Weights) (i j:Nat):Int:=
  ((List.range (min i j+1)).map (fun r=>lower v i r*lower v j r)).sum

def gramEntries (offset n:Nat) (divisor scale:Int) (v:Weights):Option (List Entry):=do
  guard (v.size=tri n ∧ 0<divisor ∧ 0<scale)
  let mut k:=offset
  let mut out:List Entry:=[]
  for i in [:n] do
    for j in [i:n] do
      let g:=gramNumerator v i j
      out:=⟨k,(if i=j then g else 2*g),divisor*scale*scale⟩::out
      k:=k+1
  return out

/-- Pricing a projected extension is valid on every fibre when every original
extension charge is bounded by the chosen price at its actual parent. -/
def projectionOK (rawDen common:Int) (tops:Weights) (owners:Array Nat)
    (columns:Array Column) (prices:Weights):Bool:=
  0<rawDen && 0<common && owners.size==columns.size &&
    (List.range owners.size).all (fun j=>
      let k:=owners[j]?.getD tops.size
      let c:=columns[j]?.getD []
      k<tops.size && c.all (fun e=>e.1<prices.size) && dot prices c≤tops[k]?.getD 0)

def projectionEntries (offset:Nat) (rawDen common:Int) (tops:Weights) (owners:Array Nat)
    (columns:Array Column) (prices:Weights):Option (List Entry):=
  if projectionOK rawDen common tops owners columns prices then
    some ((List.range tops.size).map (fun k=>⟨offset+k,tops[k]?.getD 0,rawDen*common⟩))
  else none

theorem projection_fibre {offset:Nat} {rawDen common:Int} {tops prices:Weights} {owners:Array Nat}
    {columns:Array Column} {entries:List Entry} (h:projectionEntries offset rawDen common tops owners columns prices=some entries)
    {j:Nat} (hj:j<owners.size):
    owners.size=columns.size ∧ owners[j]<tops.size ∧
    ((dot prices (columns[j]?.getD []):Int):ℝ)/common≤((tops[owners[j]]?.getD 0:Int):ℝ)/common:=by
  unfold projectionEntries at h
  split at h
  next ok=>
    simp only [projectionOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨_,pos⟩,equal⟩,all⟩:=ok
    have item:=List.all_eq_true.mp all j (List.mem_range.mpr hj)
    simp only [getElem?_pos owners j hj,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq] at item
    exact ⟨equal,item.1.1,div_le_div_of_nonneg_right (by exact_mod_cast item.2) (by exact_mod_cast pos.le)⟩
  next=>contradiction

def weightsAgree (D u:Int) (actual exported:Weights):Bool:=
  0<D && 0<u && actual.size==exported.size &&
    (List.range actual.size).all (fun j=>actual[j]?.getD 0*D==exported[j]?.getD 0*u)

theorem weights_agree {D u:Int} {actual exported:Weights} (ok:weightsAgree D u actual exported=true)
    {j:Nat} (hj:j<actual.size): ((actual[j]?.getD 0:Int):ℝ)/u=((exported[j]?.getD 0:Int):ℝ)/D:=by
  simp only [weightsAgree,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have item:=List.all_eq_true.mp ok.2 j (List.mem_range.mpr hj)
  simp only [beq_iff_eq] at item
  apply (div_eq_div_iff (by exact_mod_cast ok.1.1.2.ne') (by exact_mod_cast ok.1.1.1.ne')).mpr
  exact_mod_cast item
end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.scaled_value
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.projection_fibre
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.weights_agree
