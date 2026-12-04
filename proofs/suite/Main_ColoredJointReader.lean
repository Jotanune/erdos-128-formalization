import Main_ColoredCollectionReader
import Main_ColoredLedgerOwner
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

theorem agree_size {D u:Int} {a w:Weights} (ok:weightsAgree D u a w=true):a.size=w.size:=by
  simp only [weightsAgree,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  exact ok.1.2

theorem dot_collected {D u:Int} {a w:Weights} (ok:weightsAgree D u a w=true)
    (col:Column) (bounded:∀ e∈col,e.1<w.size):
    ((dot a col:Int):ℝ)/u=((dot w col:Int):ℝ)/D:=by
  rw [←dot_semantics,←dot_semantics]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have b:e.1<a.size:=by rw [agree_size ok];exact bounded _ he
  have exactAt:=weights_agree ok b
  calc
    _ = ((a[e.1]?.getD 0:Int):ℝ)/u*e.2:=by ring
    _ = ((w[e.1]?.getD 0:Int):ℝ)/D*e.2:=by rw [exactAt]
    _ = _:=by ring

structure Packet where
  plain : Option (Array Column)
  marked : Option (Array Column)
  tables : Array (Option LowerTable)
  owner : String
  baseCap : String
  markedCap : String
  baseWeight : String
  markedWeight : String
  linearBase : String
  linearMarked : String
  grams : String
  lower : String
  scale : Int
  ceiling : Int
  dBase : Int
  dMark : Int
  uBase : Int
  uMark : Int
  nBase : Nat
  nMark : Nat

def Packet.verified (p:Packet):Prop:=
  (program p.plain p.baseWeight p.baseCap p.dBase p.scale &&
   program p.marked p.markedWeight p.markedCap p.dMark p.scale &&
   ownerProgram p.owner p.baseCap p.markedCap p.ceiling)=true ∧
  (collectionProgram p.tables p.linearBase p.grams p.lower p.baseWeight p.dBase p.uBase p.nBase &&
   collectionProgram p.tables p.linearMarked "" "" p.markedWeight p.dMark p.uMark p.nMark)=true

/-- The numerators here are reconstructed from the original multiplier,
triangular Gram and two projected extension arrays. Each comparison uses
both original sides and its designated marked-to-unmarked owner. -/
def Packet.negative (p:Packet):Prop:=
  ∃ plain marked owner base mark,
    p.plain=some plain ∧ p.marked=some marked ∧ parseOwner p.owner=some owner ∧
    rawCollection p.tables p.linearBase p.grams p.lower p.uBase p.nBase=some base ∧
    rawCollection p.tables p.linearMarked "" "" p.uMark p.nMark=some mark ∧
    ∀ k (bound:k<owner.size),
    let t:=owner[k]
    let price:=((dot base (plain[t]?.getD []):Int):ℝ)/p.uBase+
               ((dot mark (marked[k]?.getD []):Int):ℝ)/p.uMark
    t<plain.size ∧ k<marked.size ∧ price≤(p.ceiling:ℝ)/p.scale ∧ (p.ceiling:ℝ)/p.scale<0

theorem Packet.sound (p:Packet) (ok:p.verified):p.negative:=by
  simp only [Packet.verified,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨aa,bb⟩,cc⟩,dd,ee⟩:=ok
  obtain ⟨plain,w,a,hp,hw,ha,cp⟩:=decoded aa
  obtain ⟨marked,v,b,hm,hv,hb,cm⟩:=decoded bb
  obtain ⟨owner,a',b',ho,ha',hb',oc⟩:=owner_decoded cc
  rw [ha] at ha';rw [hb] at hb';have eqA:=Option.some.inj ha';have eqB:=Option.some.inj hb';subst a';subst b'
  obtain ⟨base,w',hbase,hw',wa⟩:=collection_decoded dd
  obtain ⟨mark,v',hmark,hv',wb⟩:=collection_decoded ee
  rw [hw] at hw';rw [hv] at hv';have eqW:=Option.some.inj hw';have eqV:=Option.some.inj hv';subst w';subst v'
  refine ⟨plain,marked,owner,base,mark,hp,hm,ho,hbase,hmark,?_⟩
  intro k hk
  obtain ⟨eq,h,_,_⟩:=owner_bound oc hk
  have bg:=size_check cp;have mg:=size_check cm
  have t:owner[k]<plain.size:=by omega
  have s:k<marked.size:=by omega
  have pb:=(component_bound plain w a cp t).2.1
  have pm:=(component_bound marked v b cm s).2.1
  have total:=joint_price cp cm oc hk
  dsimp only at total ⊢
  simp only [getElem?_pos plain (owner[k]) t,getElem?_pos marked k s,Option.getD_some] at total ⊢
  rw [dot_collected wa _ pb,dot_collected wb _ pm]
  exact ⟨t,s,total⟩

end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.agree_size
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.dot_collected
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.Packet.sound
