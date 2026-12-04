import Main_ColoredCollectionProgram
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

def items (s sep:String):List String:=if s.isEmpty then [] else s.splitOn sep

def ints (s:String):Option (List Int):=(items s ",").mapM String.toInt?

def oneColumn (s:String):Option Column:=do
  let c←parseCols s
  c[0]?

def collectLinear (s:String) (u:Int) (initial:Weights):Option Weights:=
  (items s "|").foldlM (fun a line=>do
    let [denS,flagS,termS]:=line.splitOn "@" | none
    let den←denS.toInt?
    let fs←oneColumn flagS
    (items termS ";").foldlM (fun b term=>do
      let [offset,div,r,s]←ints term | none
      let es←applyLinear offset den div r s fs
      collectEntries u es b) a) initial

def collectGrams (s:String) (u:Int) (initial:Weights):Option Weights:=
  (items s "|").foldlM (fun a line=>do
    let [head,packed]:=line.splitOn "@" | none
    let [offset,n,div,scale]←ints head | none
    guard (0≤offset ∧ 0<n)
    let v←parseInts packed
    let es←gramEntries offset.toNat n.toNat div scale v
    collectEntries u es a) initial

structure LowerTable where
  owners:Array Nat
  cols:Array Column
  rowDiv:Weights
deriving Inhabited

def readLower (own cols den:String):Option LowerTable:=do
  let o←(own.splitOn ",").toArray.mapM String.toNat?
  let c←(cols.splitOn "|").toArray.mapM (fun s=>if s.isEmpty then some [] else oneColumn s)
  let d←parseInts den
  return ⟨o,c,d⟩

def projectionWeights (w raw prices:Weights) (multDen common:Int):Bool:=
  0<multDen && 0<common && w.size==raw.size && w.size==prices.size &&
    (List.range w.size).all (fun i=>
      let v:=w[i]?.getD (-1)
      let d:=raw[i]?.getD 0
      let p:=prices[i]?.getD 0
      v≥0 && 0<d && p*multDen*d==v*common)

theorem projection_weights {w raw prices:Weights} {multDen common:Int}
    (h:projectionWeights w raw prices multDen common=true) {i:Nat} (hi:i<w.size):
    let v:=w[i]?.getD (-1)
    let d:=raw[i]?.getD 0
    let p:=prices[i]?.getD 0
    0≤v ∧ 0<d ∧ (p:ℝ)/common=(v:ℝ)/((multDen:ℝ)*d):=by
  simp only [projectionWeights,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have item:=List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at item
  dsimp only
  refine ⟨item.1.1,item.1.2,?_⟩
  apply (div_eq_div_iff (by exact_mod_cast h.1.1.1.2.ne')
          (mul_ne_zero (by exact_mod_cast h.1.1.1.1.ne') (by exact_mod_cast item.1.2.ne'))).mpr
  exact_mod_cast (show prices[i]?.getD 0*(multDen*raw[i]?.getD 0)=w[i]?.getD (-1)*common by
    rw [←mul_assoc];exact item.2)

def collectLower (tables:Array (Option LowerTable)) (s:String) (u:Int) (initial:Weights):Option Weights:=
  (items s "|").foldlM (fun a line=>do
    let [head,topS,weightS,priceS]:=line.splitOn "@" | none
    let [tab,offset,rawDen,common,multDen]←ints head | none
    guard (0≤tab ∧ 0≤offset)
    let opt←tables[tab.toNat]?
    let t←opt
    let upper←parseInts topS
    let weights←parseInts weightS
    let prices←parseInts priceS
    guard (projectionWeights weights t.rowDiv prices multDen common)
    let es←projectionEntries offset.toNat rawDen common upper t.owners t.cols prices
    collectEntries u es a) initial

def rawCollection (tables:Array (Option LowerTable)) (linear grams lower:String)
    (u:Int) (n:Nat):Option Weights:=do
  let a←collectLinear linear u (Array.replicate n 0)
  let a←collectGrams grams u a
  collectLower tables lower u a

def collectionProgram (tables:Array (Option LowerTable)) (linear grams lower exportS:String)
    (D u:Int) (n:Nat):Bool:=
  ((do let a←rawCollection tables linear grams lower u n
       let w←parseInts exportS
       pure (weightsAgree D u a w)) : Option Bool).getD false

theorem collection_decoded {tables:Array (Option LowerTable)} {linear grams lower exportS:String}
    {D u:Int} {n:Nat} (ok:collectionProgram tables linear grams lower exportS D u n=true):
    ∃ actual exported,rawCollection tables linear grams lower u n=some actual ∧
    parseInts exportS=some exported ∧ weightsAgree D u actual exported=true:=by
  cases h:rawCollection tables linear grams lower u n with
  | none=>simp [collectionProgram,h] at ok
  | some a=>
    cases h₁:parseInts exportS with
    | none=>simp [collectionProgram,h,h₁] at ok
    | some w=>exact ⟨a,w,rfl,rfl,by simpa [collectionProgram,h,h₁] using ok⟩
end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.projection_weights
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.collection_decoded
