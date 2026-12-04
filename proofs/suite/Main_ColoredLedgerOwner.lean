import Main_ColoredIntegerLedger
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

def ownerCheck (owner:Array Nat) (base marks:Weights) (ceiling:Int):Bool:=
  0<base.size && owner.size==marks.size && ceiling<0 &&
    (List.range owner.size).all (fun k=>
      let t:=owner[k]?.getD base.size
      t<base.size && (base[t]?.getD 0 + marks[k]?.getD 0 ≤ ceiling))

def parseOwner (s:String):Option (Array Nat):=(s.splitOn ",").toArray.mapM String.toNat?

def ownerProgram (o a b:String) (ceiling:Int):Bool:=
  ((do let owner←parseOwner o;let base←parseInts a;let marks←parseInts b;
       pure (ownerCheck owner base marks ceiling)):Option Bool).getD false

theorem owner_decoded {o a b:String} {ceiling:Int} (ok:ownerProgram o a b ceiling=true):
    ∃ owner base marks,parseOwner o=some owner ∧ parseInts a=some base ∧
    parseInts b=some marks ∧ ownerCheck owner base marks ceiling=true:=by
  cases h:parseOwner o with
  | none=>simp [ownerProgram,h] at ok
  | some owner=>
    cases h₁:parseInts a with
    | none=>simp [ownerProgram,h,h₁] at ok
    | some base=>
      cases h₂:parseInts b with
      | none=>simp [ownerProgram,h,h₁,h₂] at ok
      | some marks=>exact ⟨owner,base,marks,rfl,rfl,rfl,by simpa [ownerProgram,h,h₁,h₂] using ok⟩

theorem owner_bound {owner:Array Nat} {base marks:Weights} {ceiling:Int} (ok:ownerCheck owner base marks ceiling=true)
    {k:Nat} (range:k<owner.size):
    owner.size=marks.size ∧ owner[k]<base.size ∧ base[owner[k]]?.getD 0+marks[k]?.getD 0≤ceiling ∧ ceiling<0:=by
  simp only [ownerCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,size⟩,neg⟩,each⟩:=ok
  have item:=List.all_eq_true.mp each k (List.mem_range.mpr range)
  simp only [Bool.and_eq_true,decide_eq_true_eq,getElem?_pos owner k range,Option.getD_some] at item
  exact ⟨size,item.1,item.2,neg⟩

theorem size_check {cols:Array Column} {w caps:Weights} {D scale:Int} (ok:checked cols w caps D scale=true):
    cols.size=caps.size ∧ 0<scale:=by
  simp only [checked,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  exact ⟨ok.1.2,ok.1.1.2⟩

/-- Both charges are evaluated on the same marked orbit and its actual unmarked owner. -/
theorem joint_price {plain marked:Array Column} {owner:Array Nat} {u v a b:Weights}
    {D₀ D₁ scale ceiling:Int} (p:checked plain u a D₀ scale=true)
    (m:checked marked v b D₁ scale=true) (h:ownerCheck owner a b ceiling=true)
    {k:Nat} (range:k<owner.size):
    let t:=owner[k]
    let original:=((dot u (plain[t]?.getD []):Int):ℝ)/D₀+((dot v (marked[k]?.getD []):Int):ℝ)/D₁
    original≤(ceiling:ℝ)/scale ∧ (ceiling:ℝ)/scale<0:=by
  obtain ⟨os,ot,ub,neg⟩:=owner_bound h range
  have hp:=size_check p
  have hm:=size_check m
  have ht:owner[k]<plain.size:=hp.1.symm ▸ ot
  have hk:k<marked.size:=by omega
  have bp:=(component_bound plain u a p ht).2.2
  have bm:=(component_bound marked v b m hk).2.2
  dsimp only
  rw [getElem?_pos plain (owner[k]) ht,getElem?_pos marked k hk]
  simp only [Option.getD_some]
  have sp:(0:ℝ)<scale:=by exact_mod_cast hp.2
  refine ⟨(add_le_add bp bm).trans ?_,div_neg_of_neg_of_pos (by exact_mod_cast neg) sp⟩
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ub) sp.le
end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.owner_decoded
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.owner_bound
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.size_check
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.joint_price
