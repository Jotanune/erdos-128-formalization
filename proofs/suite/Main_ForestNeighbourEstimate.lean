import Main_ForestNeighbourExpressions
namespace SparseHalfSuite.Cuts.NeighbourExpressions
open ForestArithmetic
noncomputable section

def prices (T x z cap P d : ℝ) :=
  let y:=1-x
  let p:=1/(2*y)
  let j:=shoreJ T x z
  values (y^2) (x*y) p (1-p) (x/y) (j/y^2) j cap P T d

theorem marked_estimates {T x z i L cap P d : ℝ} (xp : 0<x) (xh : x<1/2)
    (ic : i≤cap) (edge : i+x*(1-x)*L≤P) (dl : d≤1-L) :
    let w:=prices T x z cap P d
    let y:=1-x
    let j:=shoreJ T x z
    let μ:=j/y^2
    let r:=2*μ
    let p:=1/(2*y)
    let q:=1-p
    let h:=x/y
    let k:=4*T
    let t:=((T-(i-j))/y^2)/q
    let C:=(h*L+μ-t-k*p^2)/p
    r≥0 →
    r*(h/2-t)≤ intercept.eval w ∧ C≤slope.eval w ∧ h=NeighbourExpressions.h.eval w ∧ den.eval w≤1-L ∧
    mu.eval w=μ ∧ max q (h-t)≤degree.eval w ∧ markGap.eval w≤t-h*L := by
  intro w y j μ r p₀ q₀ h₀ k t C good
  have yp : 0<y := by dsimp [y];linarith
  have pp : 0<p₀ := by dsimp [p₀];positivity
  have qp : 0<q₀ := sub_pos.mpr ((div_lt_one (show 0<2*y by positivity)).mpr (by dsimp [y];linarith))
  let tc:=(T-cap+j)/(y^2*q₀)
  let pc:=(P-cap)/y^2
  have tform : t=(T-(i-j))/(y^2*q₀) := by dsimp [t];ring
  obtain ⟨ta,gb,sl⟩:=neighbour_price_relaxation (T:=T) (j:=j) xp xh ic edge
  change tc≤(T-(i-j))/(y^2*q₀) at ta
  change tc-pc≤(T-(i-j))/(y^2*q₀)-h₀*L at gb
  change (h₀*L+μ-(T-(i-j))/(y^2*q₀)-k*p₀^2)/p₀≤(pc+μ-tc-k*p₀^2)/p₀ at sl
  rw [←tform] at ta gb sl
  have es:=evaluations (y^2) (x*y) p₀ q₀ h₀ μ j cap P T d
  dsimp only at es
  rcases es with ⟨_,_,_,v,c,hv,dv,mv,dg,mg⟩
  have equal : (P-cap-x*y/2)/y^2+(h₀/2-tc)+((j-T)/(y^2*q₀))*q₀=pc+μ-tc-k*p₀^2 := by
    dsimp only [pc,μ,k,p₀,h₀];field_simp [qp.ne',yp.ne'];ring
  have gapEq : -(h₀/2-tc)-(P-cap-x*y/2)/y^2=tc-pc := by
    dsimp only [h₀,pc];field_simp [yp.ne'];ring
  change _≤_ ∧ _≤_ ∧ _=_ ∧ _≤_ ∧ _=_ ∧ _≤_ ∧ _≤_
  refine ⟨?_,?_,hv.symm,dv.trans_le dl,mv,?_,?_⟩
  · rw [show intercept.eval w=_ from v];exact mul_le_mul_of_nonneg_left (by dsimp [tc] at ta ⊢;linarith only [ta]) good
  · rw [show slope.eval w=_ from c]
    change C≤min (((P-cap-x*y/2)/y^2+(h₀/2-tc)+(j-T)/(y^2*q₀)*q₀)/p₀) ((pc+μ-tc-4*T*p₀*p₀)/p₀)
    rw [equal];exact le_min sl (by convert sl using 1; dsimp only [k]; ring)
  · rw [show degree.eval w=_ from dg];exact max_le_max_left _ (sub_le_sub_left ta _)
  · rw [show markGap.eval w=_ from mg]
    change max (-(h₀/2-tc)-(P-cap-x*y/2)/y^2) (tc-pc)≤_
    rw [gapEq,max_self];exact gb

theorem quadratic_estimates {T x z cap P d : ℝ} (xp : 0<x) (xh : x<1/2) :
    let w:=prices T x z cap P d
    let y:=1-x
    let j:=shoreJ T x z
    let μ:=j/y^2
    let r:=2*μ
    let p:=1/(2*y)
    let q:=1-p
    let k:=4*T
    let s:=(μ-k*p^2)/q
    coefficient.eval w≤4*(r-q)-(s-2*k*p) ∧ r*(s-r)=rhs.eval w ∧ q=NeighbourExpressions.q.eval w := by
  intro w y j μ r p₀ q₀ k s₀
  obtain ⟨se,sg⟩:=neighbour_cost_quantities (T:=T) (j:=j) xp xh
  change s₀=(j-T)/(y^2*q₀) at se
  change s₀-r=(μ*(1-2*q₀)-T/y^2)/q₀ at sg
  obtain ⟨co,rr,qq,_⟩:=evaluations (y^2) (x*y) p₀ q₀ (x/y) μ j cap P T d
  change coefficient.eval w=4*(r-q₀)-max 0 ((j-T)/(y^2*q₀)-8*T*p₀) at co
  change rhs.eval w=r*((μ*(1-2*q₀)-T/y^2)/q₀) at rr
  rw [←se] at co;rw [←sg] at rr
  refine ⟨?_,rr.symm,qq.symm⟩
  rw [co];apply sub_le_sub_left
  dsimp only [k];convert le_max_right 0 (s₀-8*T*p₀) using 1; ring
end
end SparseHalfSuite.Cuts.NeighbourExpressions
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.marked_estimates
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.quadratic_estimates
