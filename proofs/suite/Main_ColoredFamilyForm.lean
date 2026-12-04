import Main_ColoredOrdinaryFields
import Main_ColoredWedgeSigns
import Main_ColoredSecondaryWindow
import Main_ColoredProductFactors
import Main_ColoredLinearCharge
import Main_ColoredCollectionReader
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts IntegerLedger
deriving instance DecidableEq for OrdinaryPrimitive
deriving instance DecidableEq for MarkPrice

inductive Primitive where
  | one
  | base (i:Fin 28)
  | geo (i j:Fin 9)
  | simple (f:OrdinaryPrimitive)
  | mark (f:MarkPrice)
  | markMass
  deriving DecidableEq,Inhabited

inductive Formula where
  | mass (high:Bool)
  | scalar (r:ScalarRow)
  | fixed (j:Fin 9)
  | largeHalf
  | primaryHalf
  | anchor (menu:Fin 4)
  | product (f:IntervalField)
  | wedge (f:Wedge.WedgeRow)
  | ordinary (f:OrdinaryPrimitive)
  | marked (f:MarkPrice)

def asScalar : Fin 28→Option PairKind
  | ⟨0,_⟩=>some .one | ⟨1,_⟩=>some .xx | ⟨2,_⟩=>some .yy | ⟨3,_⟩=>some .xy | ⟨4,_⟩=>some .total
  | ⟨6,_⟩=>some .internal | ⟨7,_⟩=>some .large | ⟨8,_⟩=>some .crossing | _=>none
def unit (p q:Primitive):ℚ:=if p=q then 1 else 0

def Formula.coeff (q:Formula) (idx:Fin 17) (p:Primitive):ℚ:=
  let r:=archiveCutPrice idx
  let b:=archiveWedgeBudget idx
  match q with
  | .mass high=>let bound:=if high then r.region.xh else r.region.xl
                (if high then -1 else 1)*(unit p (.base 10)-bound*unit p (.base 9))
  | .scalar tag=>
    match p with
    | .base j=>((asScalar j).map (fun k=>scalarCoeffs r tag k/(if j=3 then 2 else 1))).getD 0
    | _=>0
  | .fixed j=>unit p (.base ⟨11+j.val,by omega⟩)
  | .largeHalf=>unit p (.base 7)-(489/5000)*unit p (.base 2)
  | .primaryHalf=>unit p (.base 26)-(489/20000)*unit p (.base 27)
  | .anchor choice=>
    match p with
    | .base j=>if 20≤j.val ∧ j.val<26 then
                let t:=anchorQuotas r.region.xl r.region.xh choice
                anchorWeights t.1 t.2 ⟨(j.val-20)%6,Nat.mod_lt _ (by decide)⟩ else 0
    | _=>0
  | .product f=>
    match p with
    | .geo i j=>let L:=boundFactor r f false
                let U:=boundFactor r f true
                fieldScale r f*(L (kind i)*U (kind j)+(if i=j then 0 else L (kind j)*U (kind i)))
    | _=>0
  | .wedge f=>let v:=b.coefficients f
              v.1*unit p .one+v.2.1*unit p (.simple (.wedge false))+v.2.2*unit p (.simple (.wedge true))
  | .ordinary k=>unit p (.simple k)
  | .marked (.regime high)=>(if high then 1 else -1)*unit p (.mark (.regime true))
  | .marked k=>unit p (.mark k)

structure Axis where
  primitive:Primitive
  offset:Nat
  width:Nat
  divisor:Int

abbrev Signature:=Int×Int×ℚ

def rawSignature (t:LinearTerm):Signature:=(t.offset,t.divisor,(t.numerator:ℚ)/t.denominator)
def expectedSignature (f:Formula) (idx:Fin 17) (a:Axis):Signature:=(a.offset,a.divisor,f.coeff idx a.primitive)
def nonzeroAxes (axes:List Axis) (idx:Fin 17) (f:Formula):List Axis:=
  axes.filter (fun a=>f.coeff idx a.primitive≠0)

def checkedTerms (axes:List Axis) (idx:Fin 17) (f:Formula) (raw:List LinearTerm):Bool:=
  raw.all (fun t=> t.denominator>0 && 0≤t.offset && 0<t.divisor) &&
  decide ((raw.map rawSignature).Perm ((nonzeroAxes axes idx f).map (expectedSignature f idx)))

theorem checked_coefficients (axes:List Axis) (idx:Fin 17) (f:Formula) (raw:List LinearTerm)
    (ok:checkedTerms axes idx f raw=true):
    (raw.map rawSignature).Perm ((nonzeroAxes axes idx f).map (expectedSignature f idx)):=by
  simp only [checkedTerms,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

def formulaTerm (s:String):Option LinearTerm:=do
  let [o,d,num,den]←ints s | none
  return ⟨o,d,num,den⟩

def formulaGroup (axes:List Axis) (idx:Fin 17) (f:Formula) (line:String):Bool:=
  ((do
    let [denS,flagS,termS]:=line.splitOn "@" | none
    let d←denS.toInt?
    let fs←oneColumn flagS
    let ts←(items termS ";").mapM formulaTerm
    let nz:=axes.filter (fun a=>f.coeff idx a.primitive≠0)
    pure (d>0 && checkedTerms axes idx f ts && fs.all (fun e=>e.2>0 && nz.all (fun a=>e.1<a.width)))):Option Bool).getD false

def formulaTape (idx:Fin 17) (axes:List Axis) (fs:List Formula) (s:String):Bool:=
  let lines:=items s "|"
  fs.length==lines.length && (fs.zip lines).all (fun (f,row)=>formulaGroup axes idx f row)

theorem formula_flags (idx:Fin 17) (axes:List Axis) (fs:List Formula) (s:String)
    (ok:formulaTape idx axes fs s=true):
    fs.length=(items s "|").length ∧ ∀ p∈fs.zip (items s "|"),formulaGroup axes idx p.1 p.2=true:=by
  simp only [formulaTape,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  exact ok
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.checked_coefficients
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.formula_flags
