import Main_ColoredSeparatedPrices
import Main_ColoredSampledMoves
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

def kindIndex:PairKind→Fin 9
  | .one=>0 | .mass=>1 | .xx=>2 | .yy=>3 | .xy=>4 | .internal=>5 | .large=>6 | .crossing=>7 | .total=>8
def pairEnum:Fin 9≃PairKind:=⟨kind,kindIndex,(fun i=>by fin_cases i <;> rfl),(fun k=>by cases k <;> rfl)⟩

theorem pairKind_sum (a:PairKind→ℝ):(∑ j:Fin 9,a (kind j))=∑ k:PairKind,a k:=pairEnum.sum_comp a

theorem oriented_product (l u:Fin 9→ℝ) (s:Fin 9→Fin 9→ℝ) (sym:∀ i j,s i j=s j i) (t:ℝ):
    (coordinates.map (fun p=>t*(l p.1*u p.2+(if p.1=p.2 then 0 else l p.2*u p.1))*s p.1 p.2)).sum=
    t*∑ i:Fin 9,∑ j:Fin 9,l i*u j*s i j:=by
  let f (i j:Fin 9):ℝ:=l i*u j*s i j
  let a (i j:Fin 9):ℝ:=(f i j+f j i)/2
  have asy i j:a i j=a j i:=by unfold a;ring
  have point (i j:Fin 9):(if i≤j then t*(l i*u j+(if i=j then 0 else l j*u i))*s i j else 0)=
      t*upperEntry i j (a i j):=by
    rcases lt_trichotomy i j with lo|eq|hi
    · simp [lo.le,lo.ne,lo,upperEntry,a,f,sym j i];ring
    · subst j;simp [upperEntry,a,f];ring
    · simp [not_le_of_gt hi,hi.ne',not_lt_of_ge hi.le,upperEntry]
  change ((upperCoordinates 9).map (fun p=>t*(l p.1*u p.2+(if p.1=p.2 then 0 else l p.2*u p.1))*s p.1 p.2)).sum=_
  rw [upper_price (fun i j=>t*(l i*u j+(if i=j then 0 else l j*u i))*s i j)]
  simp_rw [point,←Finset.mul_sum]
  rw [upper_triangle a asy]
  have equal:(∑ i,∑ j,f j i)=∑ i,∑ j,f i j:=Finset.sum_comm
  apply congrArg (t*·)
  change (∑ i,∑ j,(f i j+f j i)/2)=∑ i,∑ j,f i j
  simp only [div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib,equal]
  ring

theorem geo_price_exact {I:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (S:Finset I) (w:V I) (hw:capacities w) (sy:symm (matrixOf E)) (tag:Nat) (i j:Fin 9):
    sampled E S w tag (.geo i j)=geoValue (matrixOf E) w S (kind i)*geoValue (matrixOf E) w S (kind j)*
      average (productLaw w w) (pairClass E S tag):=by
  have point (u:Fin 6→I):Primitive.payoff (.geo i j) tag (observation E S u)=
      geoSample (matrixOf E) S (kind i) (u 0,u 1)*geoSample (matrixOf E) S (kind j) (u 2,u 3)*pairClass E S tag (u 4,u 5):=by
    have pay:=label_moment E S i j tag u
    dsimp only at pay
    by_cases h:pairTag ((observation E S u).1 4) ((observation E S u).1 5) ((observation E S u).2 4 5)=tag <;>
      simpa only [Primitive.payoff,geoInteger,h,if_true,if_false,Nat.cast_zero,Int.cast_natCast,zero_div] using pay
  unfold sampled
  simp_rw [point]
  rw [triple_factor,geo_mean _ sy w hw,geo_mean _ sy w hw]

theorem CutInstance.sample_product {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
    {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17} (h:CutInstance i E S w x z L) (tag:Nat) (f:IntervalField):
    0≤priceOn allOperands ((Formula.product f).coeff i) (sampled E S w tag):=by
  let b:=archiveCutPrice i
  let l (k:PairKind):ℝ:=boundFactor b f false k
  let u (k:PairKind):ℝ:=boundFactor b f true k
  let v (k:PairKind):ℝ:=geoValue (matrixOf E) w S k
  let F:=average (productLaw w w) (pairClass E S tag)
  let t:ℝ:=fieldScale b f
  let C (k j:Fin 9):ℝ:=sampled E S w tag (.geo k j)
  have matrix (k j:Fin 9):C k j=v (kind k)*v (kind j)*F:=geo_price_exact E S w h.probability
    (Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree).symmetry tag k j
  have sym k j:C k j=C j k:=by rw [matrix,matrix];ring
  have bnd:=product_factors b (low_shore_certificates i).1 h.clipped f
  have eq:=cut_pair_coordinates (matrixOf E) (Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree).symmetry
    w h.probability S h.mass h.right h.cross
  have positive:=product_row_nonnegative E w h.probability S l u tag (by simpa only [eq,l] using bnd.2 false)
    (by simpa only [eq,u] using bnd.2 true)
  rw [product_bill]
  have replacement (p:Fin 9×Fin 9):((fieldScale b f*(boundFactor b f false (kind p.1)*boundFactor b f true (kind p.2)+
      (if p.1=p.2 then 0 else boundFactor b f false (kind p.2)*boundFactor b f true (kind p.1))):ℚ):ℝ)*
        sampled E S w tag (.geo p.1 p.2)=t*(l (kind p.1)*u (kind p.2)+(if p.1=p.2 then 0 else l (kind p.2)*u (kind p.1)))*C p.1 p.2:=by
    by_cases p.1=p.2 <;> simp [*,b,l,u,t,C]
  let c (p:Fin 9×Fin 9):ℚ:=fieldScale b f*(boundFactor b f false (kind p.1)*boundFactor b f true (kind p.2)+(if p.1=p.2 then 0 else boundFactor b f false (kind p.2)*boundFactor b f true (kind p.1)))
  change 0≤(coordinates.map (fun p=>(c p:ℝ)*sampled E S w tag (.geo p.1 p.2))).sum
  have mapped:(coordinates.map (fun p=>(c p:ℝ)*sampled E S w tag (.geo p.1 p.2))).sum=(coordinates.map (fun p=>t*(l (kind p.1)*u (kind p.2)+(if p.1=p.2 then 0 else l (kind p.2)*u (kind p.1)))*C p.1 p.2)).sum:=by
    apply congrArg List.sum;apply List.map_congr_left;intro p _;exact replacement p
  rw [mapped,oriented_product (fun k=>l (kind k)) (fun k=>u (kind k)) C sym t]
  simp_rw [matrix]
  have expand (a b:Fin 9→ℝ):(∑ k,∑ j,l (kind k)*u (kind j)*(a k*b j*F))=
      (∑ k,l (kind k)*a k)*(∑ j,u (kind j)*b j)*F:=by
    simp only [Finset.sum_mul_sum,Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro j _;ring
  rw [expand, pairKind_sum (fun k=>l k*v k),pairKind_sum (fun k=>u k*v k)]
  exact mul_nonneg bnd.1.le positive
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.pairKind_sum
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.oriented_product
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.geo_price_exact
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.sample_product
