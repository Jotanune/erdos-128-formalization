import Main_ColoredSmallFields
import Main_ColoredSmallerCover
import Main_ColoredCollectionData
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

def smallRank {n:Nat} (p:Fin n→Fin n):Nat:=((List.finRange n).map (fun i=>(n-1-i.val).factorial*
    ((List.finRange n).filter (fun j=>i<j && p j<p i)).length)).sum
def rankCheck {n:Nat} (s:SmallAtlas n) (hn:0<n):Bool:=bounded n.factorial (fun p=>smallRank (s.fwd hn p)==p)

noncomputable def lowerEnumeration {n:Nat} (s:SmallAtlas n) (hn:0<n) (ps:s.perms hn=true)
    (rk:rankCheck s hn=true):Fin n.factorial ≃ Equiv.Perm (Fin n):=
  let f (i:Fin n.factorial):=s.equiv hn ps i i.isLt
  have inv (i:Fin n.factorial):smallRank (f i)=i.val:=beq_iff_eq.mp (((bounded_iff _ _).mp rk) i i.isLt)
  have injective:Function.Injective f:=by intro i j eq;apply Fin.ext;rw [←inv i,←inv j,eq]
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨injective,by rw [Fintype.card_fin,Fintype.card_perm,Fintype.card_fin]⟩)

theorem lower_enumeration_mean {n:Nat} (s:SmallAtlas n) (hn:0<n) (ps:s.perms hn=true)
    (rk:rankCheck s hn=true) (a:AuxMask n) (f:AuxMask n→ℝ):
    auxMean f a=(∑ p:Fin n.factorial,f (auxPull a (s.fwd hn p)))/(n.factorial:ℝ):=by
  let old:=Fintype.ofInjective (fun t:Equiv.Perm (Fin n)=>(t:Fin n→Fin n)) (fun _ _ h=>Equiv.ext (congrFun h))
  have inst:old=(@Equiv.instFintype (Fin n) (Fin n) _ _ _ _):=Subsingleton.elim _ _
  have card:@Fintype.card _ old=n.factorial:=by rw [inst,Fintype.card_perm,Fintype.card_fin]
  unfold auxMean symmetrize
  change (∑ p∈@Finset.univ _ old,f (auxPull a p))/(@Fintype.card _ old:ℝ)=_
  rw [card]
  apply congrArg (fun x:ℝ=>x/n.factorial)
  exact ((lowerEnumeration s hn ps rk).sum_comp (fun p:Equiv.Perm (Fin n)=>f (auxPull a p))).symm

def smallWords {n:Nat} (s:SmallAtlas n) (hn:0<n) (f:AuxMask n→Column) (a:AuxMask n):Column:=
  (List.range n.factorial).flatMap (fun p=>f (auxPull a (s.fwd hn p)))

def sparseFields {α:Type} (num:α→Int) (start:Nat):List α→Column
  | []=>[]
  | f::fs=>let z:=num f
           let tail:=sparseFields num (start+1) fs
           if z=0 then tail else (start,z)::tail

def fieldList {n:Nat} {α:Type} (fs:List α) (num:α→AuxMask n→Int) (a:AuxMask n):Column:=
  sparseFields (fun f=>num f a) 0 fs

theorem sparse_before {α:Type} (num:α→Int) (xs:List α) {j s:Nat} (h:j<s):
    incidence j (sparseFields num s xs)=0:=by
  induction xs generalizing s with
  | nil=>rfl
  | cons f xs ih=>
    have t:=ih (s:=s+1) (by omega)
    simp only [sparseFields]
    by_cases z:num f=0
    · simpa only [z,if_pos] using t
    · simp [z,incidence,Ne.symm (Nat.ne_of_lt h)] at t ⊢
      exact t

theorem sparse_value {α:Type} (num:α→Int) (xs:List α) (j:Nat) (hj:j<xs.length) (s:Nat):
    incidence (s+j) (sparseFields num s xs)=num xs[j]:=by
  induction xs generalizing j s with
  | nil=>simp at hj
  | cons f xs ih=>
    cases j with
    | zero=>
      have t:=sparse_before num xs (j:=s) (s:=s+1) (by omega)
      by_cases z:num f=0 <;> simp [sparseFields,z,incidence] at t ⊢ <;> omega
    | succ j=>
      have b:j<xs.length:=by simpa using hj
      have t:=ih j b (s+1)
      have shift:s+(j+1)=s+1+j:=by omega
      have ne:s≠s+1+j:=by omega
      by_cases z:num f=0 <;> simp [sparseFields,z,incidence,ne,shift] at t ⊢ <;> exact t

def smallRowCheck {n:Nat} (s:SmallAtlas n) (hn:0<n) {α:Type} (fs:List α) (num:α→AuxMask n→Int)
    (k:Nat) (table:LowerTable):Bool:=
  let den:Nat:=n.factorial*23500000
  match table.cols[k]? with
  | none=>false
  | some raw=> let scaled:=raw.map (fun (j,v)=>(j,v*((den:Int)/(atW table.rowDiv j))))
               histogram fs.length scaled==histogram fs.length (smallWords s hn (fieldList fs num) (s.rep k))

def smallTableCheck {n:Nat} (s:SmallAtlas n) (hn:0<n) {α:Type} (fs:List α) (num:α→AuxMask n→Int)
    (q:Option LowerTable):Bool:=
  match q with
  | none=>false
  | some t=>
    s.owner==t.owners && t.cols.size==s.owner.size && t.rowDiv.size==fs.length &&
    t.rowDiv.all (fun d=>0<d && d∣(n.factorial*23500000:Int)) &&
    bounded t.cols.size (fun k=>smallRowCheck s hn fs num k t)

theorem small_table_entries {n:Nat} (s:SmallAtlas n) (hn:0<n) {α:Type} (fs:List α) (num:α→AuxMask n→Int)
    {t:LowerTable} (h:smallTableCheck s hn fs num (some t)=true) {j:Nat} (hj:j<t.cols.size):
    s.owner=t.owners ∧ t.cols.size=s.owner.size ∧ t.rowDiv.size=fs.length ∧ smallRowCheck s hn fs num j t=true:=by
  simp only [smallTableCheck,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,((bounded_iff _ _).mp h.2) j hj⟩
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.sparse_before
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.sparse_value
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.lower_enumeration_mean
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.small_table_entries
