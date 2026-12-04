import Main_PolicyTerminalPhysical
import R2_Census
open Finset R3Spectral SpectralReplay R2Census
namespace SparseHalfSuite.Census

def scalePrice:Primal→Int
  | .cut _=>1
  | .gram scale _=>(scale:Int)^2

def unitPrice:Primal→Nat→Nat→Int
  | .cut side,i,j=>if side.testBit i==side.testBit j then 2 else 0
  | .gram scale v,i,j=>(scale:Int)^2+R2Census.dot v[i]! v[j]!

def charge (g:Graph) (p:Primal) (i j:Nat):Int:=
  if g.adj i j then Int.ofNat (g.units[i]!*g.units[j]!)*unitPrice p i j else 0

def innerCharge (g:Graph) (p:Primal) (i:Nat) (js:List Nat) (a:Int):Int:=Id.run do
  let mut val:=a
  for j in js do
    if g.adj i j then val:=val+Int.ofNat (g.units[i]!*g.units[j]!)*unitPrice p i j
  return val

def outerCharge (g:Graph) (p:Primal) (is:List Nat) (a:Int):Int:=Id.run do
  let mut val:=a
  for i in is do
    val:=innerCharge g p i (List.range i) val
  return val

theorem inner_charge (g:Graph) (p:Primal) (i:Nat) (js:List Nat) (a:Int):
    innerCharge g p i js a=a+(js.map (charge g p i)).sum:=by
  induction js generalizing a with
  | nil=>simp [innerCharge]
  | cons j js ih=>
    rw [show innerCharge g p i (j::js) a=innerCharge g p i js (a+charge g p i j) by
      by_cases h:g.adj i j=true <;> simp [innerCharge,charge,h,List.forIn_cons]]
    rw [ih];simp [add_assoc]

theorem outer_charge (g:Graph) (p:Primal) (is:List Nat) (a:Int):
    outerCharge g p is a=a+(is.map (fun i=>((List.range i).map (charge g p i)).sum)).sum:=by
  induction is generalizing a with
  | nil=>simp [outerCharge]
  | cons i is ih=>
    rw [show outerCharge g p (i::is) a=outerCharge g p is (innerCharge g p i (List.range i) a) by
      simp [outerCharge,List.forIn_cons]]
    rw [ih,inner_charge];simp [add_assoc]

def tally (g:Graph) (p:Primal):Int:=outerCharge g p (List.range g.units.size) 0

def Admissible (g:Graph):Primal→Prop
  | .cut _=>True
  | .gram k a=>0<k ∧ a.size=g.units.size ∧ ∀ j (h:j<a.size),a[j].size=a[0]!.size ∧ R2Census.dot a[j] a[j]≤(k:Int)^2

theorem packet (g:Graph) (p:Primal) (ok:R2Census.bound g p=true):
    g.valid=true ∧ Admissible g p ∧ 100*tally g p≤7*(g.units.toList.sum:Int)*(g.units.toList.sum:Int)*scalePrice p:=by
  by_cases good:g.valid=true
  · refine ⟨good,?_⟩
    cases p with
    | cut b=>
      refine ⟨True.intro,?_⟩
      simp only [R2Census.bound,good,Bool.not_true,Bool.false_eq_true,if_false] at ok
      exact of_decide_eq_true ok
    | gram k a=>
      let rows:=a.all (fun r=>r.size == a[0]!.size && R2Census.dot r r≤(Int.ofNat k)^2)
      let guard:Bool:=k == 0 || a.size != g.units.size || !rows
      have result:R2Census.bound g (.gram k a)=(if guard then false else decide
            (100*tally g (.gram k a)≤7*(g.units.toList.sum:Int)*(g.units.toList.sum:Int)*scalePrice (.gram k a))):=by
        unfold R2Census.bound;simp only [good,Bool.not_true,Bool.false_eq_true,if_false];rfl
      rw [result] at ok
      have shape:guard=false:=by
        by_contra ng
        have no:=Bool.eq_true_of_not_eq_false ng
        rw [if_pos no] at ok;contradiction
      have nz:k≠0:=by intro z;rw [show guard=true by simp [guard,z]] at shape;contradiction
      have ar:a.size=g.units.size:=by
        by_contra e;rw [show guard=true by simp [guard,e]] at shape;contradiction
      have ra:rows=true:=by
        by_contra e;rw [show guard=true by simp [guard,Bool.eq_false_iff.mpr e]] at shape;contradiction
      have rr:=Array.all_eq_true.mp ra
      refine ⟨⟨Nat.pos_of_ne_zero nz,ar,fun j hj=>?_⟩,?_⟩
      · have row:=rr j hj
        simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using row
      · simpa only [shape,Bool.false_eq_true,if_false,decide_eq_true_eq] using ok
  · simp [R2Census.bound,good] at ok

theorem dot_sum (r s:Array Int):R2Census.dot r s=∑ k:Fin r.size,r[k.val]!*s[k.val]!:=by
  let F:=fun k:Nat=>r[k]!*s[k]!
  have app (xs:List Nat) (a:Int):xs.foldl (fun u j=>u+F j) a=a+(xs.map F).sum:=by
    induction xs generalizing a with
    | nil=>simp
    | cons h t ih=>simp [ih,add_assoc]
  rw [Fin.sum_univ_eq_sum_range F,show R2Census.dot r s=(List.range r.size).foldl (fun u j=>u+F j) 0 by rfl,app]
  have eq:(List.range r.size).toFinset=range r.size:=by ext i;simp
  simpa only [zero_add,eq] using (List.sum_toFinset F (l:=List.range r.size) List.nodup_range).symm

end SparseHalfSuite.Census
#print axioms SparseHalfSuite.Census.inner_charge
#print axioms SparseHalfSuite.Census.outer_charge
#print axioms SparseHalfSuite.Census.packet
#print axioms SparseHalfSuite.Census.dot_sum
