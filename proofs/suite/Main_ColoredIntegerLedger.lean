import Main_ColoredCollectedWeights
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

abbrev Weights:=Array Int
abbrev Column:=List (Nat×Int)
def dot (w : Weights) (c : Column):Int:=(c.map (fun v=>w[v.1]?.getD 0*v.2)).sum

def parseInts (s:String):Option Weights:=(s.splitOn ",").toArray.mapM String.toInt?
private def readPairs : List String→List (Nat×Int)→Option Column
  | [],acc=>some acc.reverse
  | k::v::rest,acc=>do readPairs rest ((←k.toNat?,←v.toInt?)::acc)
  | _,_=>none
def parseCols (s:String):Option (Array Column):=(s.splitOn "|").toArray.mapM (fun t=>readPairs (t.splitOn ",") [])

def checked (cols:Array Column) (w caps:Weights) (D scale:Int):Bool:=
  0<D && 0<scale && cols.size==caps.size &&
      (List.range cols.size).all (fun k=>
        let c:=cols[k]?.getD []
        c.all (fun e=>e.1<w.size) && decide (scale*dot w c≤D*caps[k]?.getD 0))

def program (c : Option (Array Column)) (w a : String) (D scale:Int):Bool:=
  ((do let cols←c; let ws←parseInts w;let caps←parseInts a;pure (checked cols ws caps D scale)):Option Bool).getD false

theorem decoded {c : Option (Array Column)} {w a : String} {D scale:Int} (ok : program c w a D scale=true):
    ∃ cols ws caps,c=some cols ∧ parseInts w=some ws ∧ parseInts a=some caps ∧ checked cols ws caps D scale=true:=by
  cases h:c with
  | none=>simp [program,h] at ok
  | some cols=>
    cases h₁:parseInts w with
    | none=>simp [program,h,h₁] at ok
    | some ws=>
      cases h₂:parseInts a with
      | none=>simp [program,h,h₁,h₂] at ok
      | some caps=>exact ⟨cols,ws,caps,rfl,rfl,rfl,by simpa [program,h,h₁,h₂] using ok⟩

theorem component_bound (cols:Array Column) (w caps:Weights) {D scale:Int} (ok:checked cols w caps D scale=true)
    {k:Nat} (range:k<cols.size):
    cols.size=caps.size ∧ (∀ e∈cols[k],e.1<w.size) ∧ ((dot w cols[k]:Int):ℝ)/D≤((caps[k]?.getD 0:Int):ℝ)/scale:=by
  simp only [checked,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨den,sc⟩,size⟩,each⟩:=ok
  have item:=List.all_eq_true.mp each k (List.mem_range.mpr range)
  simp only [Bool.and_eq_true,decide_eq_true_eq,getElem?_pos cols k range,Option.getD_some] at item
  refine ⟨size,fun e he=>of_decide_eq_true (List.all_eq_true.mp item.1 e he),?_⟩
  apply (div_le_div_iff₀ (by exact_mod_cast den) (by exact_mod_cast sc)).mpr
  exact_mod_cast (show dot w cols[k]*scale≤caps[k]?.getD 0*D from by simpa only [mul_comm] using item.2)

theorem dot_semantics (w:Weights) (D:Int) (col:Column):
    (col.map (fun e=>((w[e.1]?.getD 0:Int):ℝ)*(e.2:ℝ)/(D:ℝ))).sum=((dot w col:Int):ℝ)/D:=by
  induction col with
  | nil=>simp [dot]
  | cons p rest ih=>
    simp only [List.map_cons,List.sum_cons,ih]
    simp [dot,List.map_cons,List.sum_cons,add_div]
end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.decoded
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.component_bound
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.dot_semantics
