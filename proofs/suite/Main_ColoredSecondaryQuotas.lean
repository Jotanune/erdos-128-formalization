import Main_ColoredCoreOnProjection
import Main_ColoredSecondaryPurchase
import Main_ColoredAuxiliaryCubic
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts Minimum PentagonGluing DegreeReduction CubicLaw
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]

theorem shade_partition (S U V:Finset I) (parts:U∪V=Sᶜ) (dis:Disjoint U V):
    U⊆Sᶜ ∧ shade S U 2=V:=by
  constructor
  · rw [←parts];exact subset_union_left
  · ext i
    have d:=Finset.disjoint_left.mp dis
    have ht:i∈U∨i∈V ↔ i∉S:=by rw [←Finset.mem_union,parts];exact Finset.mem_compl
    simp only [shade,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_false,mem_sdiff,mem_compl]
    constructor
    · intro ⟨out,off⟩;exact (ht.mpr out).resolve_left off
    · intro y;exact ⟨ht.mp (Or.inr y),fun z=>d z y⟩

omit [Fintype I] in
theorem pair_as_product (A:M I) (U V:Finset I) (p:I×I):
    pairSame A U V p=A p.1 p.2*memberPay U p.1*memberPay V p.2:=by
  by_cases a:p.1∈U <;> by_cases b:p.2∈V <;> simp [pairSame,memberPay,a,b]

theorem quota_on_shore (E:I→I→Prop) [DecidableRel E] (S U V:Finset I) (parts:U∪V=Sᶜ)
    (dis:Disjoint U V) (rate:Fin 3) (side:Bool) (tail:Option (Fin 3)) (u:Fin 4→I):
    (((SubcutField.quota rate side tail).num (auxObservation E S U u):Int):ℝ)/23500000=
    secondarySample (matrixOf E) S U V (shade S U (tail.getD 0)) (rate.val/10) (489/20000) tail.isSome side u:=by
  obtain ⟨sub,eq⟩:=shade_partition S U V parts dis
  have x:shade S U 0=S:=by simp [shade]
  have m:shade S U 1=U:=by simp [shade]
  have pairs (v:Fin 4→I):fourPairs I v=((v 0,v 1),(v 2,v 3)):=rfl
  cases tail <;> cases side <;>
    simp only [SubcutField.num,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_one,Int.cast_ofNat,
      Int.cast_natCast,Int.cast_neg,observable_class E S U sub,observable_edge,eq,x,m,Option.getD,Option.isSome,
      secondarySample,secondaryBase,secondaryLine,pricePolynomial,sampledQuota,Pi.add_apply,Pi.sub_apply,
      independentProduct,diagPrice,crossPrice,pair_as_product,Function.comp_apply,pairs,Bool.false_eq_true,if_false,if_true] <;> ring

theorem projected_quotas (E:I→I→Prop) [DecidableRel E] (tf:R4Sphere.TF (matrixOf E))
    (w:V I) (hw:capacities w) (S U V:Finset I) (parts:U∪V=Sᶜ) (dis:Disjoint U V) (small:value w U≤value w V)
    (xp:0<value w S) (band:value w S≤4339/10000) (bad:489/20000≤beta (matrixOf E) w)
    (bi:DiscreteParts 2 (1/16)) (tri:DiscreteParts 3 (1/36)) (r:Fin 3) (side:Bool) (tail:Option (Fin 3)):
    0≤average (sample w 4) (fun u=>(((SubcutField.quota r side tail).num (auxObservation E S U u):Int):ℝ)/23500000):=by
  simp_rw [quota_on_shore E S U V parts dis]
  have lim:(r.val:ℝ)≤2:=by exact_mod_cast (show r.val≤2 by omega)
  exact secondary_purchase_rows (matrixOf E) tf w hw S U V _ parts dis small xp band
    ⟨by positivity,by linarith only [lim]⟩ bi tri bad _ _
end
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.shade_partition
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.pair_as_product
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.quota_on_shore
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projected_quotas
