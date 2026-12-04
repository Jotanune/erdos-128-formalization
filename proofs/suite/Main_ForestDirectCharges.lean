import Main_ForestDirectGeometry
namespace SparseHalfSuite.Cuts.DirectPanels
open Forest
noncomputable section

theorem cut_prices (b : OuterRecord) {T x z i L : ℝ} (J H D : ℝ) (xp : 0<x) (xh : x<1/2)
    (ic : i≤b.ih) (edge : i+x*(1-x)*L≤b.priceHi bandBottom) (jn : 0≤shoreJ T x z) :
    let a:=cutAt T x z i L J H D
    let u:=entries b T x z i L
    a.slope i≤slopeE.eval u ∧ a.r*(a.h/2-a.price i)≤meanE.eval u ∧
    a.r/2*max 0 (a.h/2-a.price i)≤positiveE.eval u := by
  intro a u
  let y:=1-x
  let j:=shoreJ T x z
  let p:=1/(2*y)
  let q:=1-p
  let μ:=j/y^2
  let h:=x/y
  let pc:=(T-b.ih+j)/(y^2*q)
  let pa:=(T-(i-j))/(y^2*q)
  have yp : 0<y:=by dsimp only [y];linarith
  have pp : 0<p:=by dsimp only [p];positivity
  have qp : 0<q:=sub_pos.mpr ((div_lt_one (show 0<2*y by linarith)).mpr (by dsimp only [y];linarith))
  have mu0 : 0≤μ:=div_nonneg jn (sq_nonneg _)
  have inexpensive : pc≤pa:=div_le_div_of_nonneg_right (by linarith only [ic] : T-b.ih+j≤T-(i-j)) (mul_nonneg (sq_nonneg _) qp.le)
  have rel:=neighbour_price_relaxation (T:=T) (j:=j) xp xh ic edge
  have price : a.price i=pa:=by
    change ((T-i+y^2*(2*(j/y^2)/2))/y^2)/q=(T-(i-j))/(y^2*q);field_simp;ring
  have tc : priceE.eval u=pc:=by simp only [u,priceE,tape_div,tape_mul,tape_sub,tape_add,eval_tE,eval_capE,eval_jE,eval_yyE,eval_qE];rfl
  have delt : deltaE.eval u=h/2-pc:=by simp only [deltaE,tape_sub,tape_div,eval0,eval1,eval2,eval4,eval8,tc];rfl
  have normal : μ-4*T*p^2=(j-T)/y^2:=by dsimp only [μ,p];field_simp;ring
  have slope : a.slope i=(h*L+μ-pa-4*T*p^2)/p:=by unfold CutAmounts.slope;rw [price];change (h*L+2*μ/2-pa-4*T*p^2)/p=_;ring
  constructor
  · rw [slope];simp only [slopeE,tape_min,tape_div,tape_sub,tape_add,tape_mul,eval0,eval1,eval2,eval4,eval8,tc]
    change (h*L+μ-pa-4*T*p^2)/p ≤ min ((h*L+(j-T)/y^2-pc)/p) ((((b.priceHi bandBottom:ℝ)-b.ih)/y^2+μ-pc-4*T*p*p)/p)
    refine le_min (div_le_div_of_nonneg_right (by linarith only [inexpensive,normal]) pp.le) ?_
    have last:=rel.2.2
    change (h*L+μ-pa-4*T*p^2)/p≤(_+μ-pc-4*T*p^2)/p at last
    convert last using 1;ring
  · rw [price];simp only [meanE,positiveE,tape_mul,tape_max,eval0,eval1,eval2,eval4,eval8,delt]
    change 2*μ*(h/2-pa)≤2*μ*(h/2-pc) ∧ (2*μ)/2*max 0 (h/2-pa)≤μ*max 0 (h/2-pc)
    rw [show 2*μ/2=μ by ring]
    exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left inexpensive _) (by linarith),
      mul_le_mul_of_nonneg_left (max_le_max_left 0 (sub_le_sub_left inexpensive _)) mu0⟩

end
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.cut_prices
