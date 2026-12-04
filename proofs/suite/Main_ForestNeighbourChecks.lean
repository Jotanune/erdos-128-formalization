import Main_ForestNeighbourEstimate
namespace SparseHalfSuite.Cuts.NeighbourExpressions
open ForestArithmetic
noncomputable section

theorem marked_check_excludes {T x z i L cap P d : ℝ} (tp : 0≤T) (xp : 0<x) (xh : x<1/2)
    (ic : i≤cap) (edge : i+x*(1-x)*L≤P) (dl : d≤1-L) (jn : 0≤shoreJ T x z)
    (box : Fin 11→QInterval) (inside : BoxContains box (prices T x z cap P d))
    (b : Budget) (ok : b.checked box=true) : ¬NeighbourOuter T x z i L := by
  intro physically
  let y:=1-x
  let p:=1/(2*y)
  let q:=1-p
  let μ:=shoreJ T x z/y^2
  let e:=prices T x z cap P d
  have yp : 0<y := by dsimp [y];linarith
  have qp : 0<q := sub_pos.mpr ((div_lt_one (show 0<2*y by positivity)).mpr (by dsimp [y];linarith))
  have k0 : 0≤4*T := by linarith
  have r0 : 0≤2*μ := mul_nonneg (by norm_num) (div_nonneg jn (sq_nonneg _))
  obtain ⟨n,J,n0,nq,quad,j0,tariff,_,choice⟩:=physically
  have ⟨al,bu,qu⟩:=quadratic_estimates (T:=T) (z:=z) (cap:=cap) (P:=P) (d:=d) xp xh
  have ⟨vu,cu,hval,dval,mval,uu,gl⟩:=marked_estimates (z:=z) (T:=T) xp xh ic edge dl r0
  simp only [Budget.checked,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨a,bv,Q,v,c,H,den,m,U,g,roots,hp,dp,Up,strictA,strictB⟩:=ok
  have boundQ := qu.le.trans (Expr.checkUpper_sound _ _ _ inside _ Q)
  have root : q≤(b.N:ℝ) ∨ (0≤8*(b.N:ℝ)+(b.a:ℝ) ∧ (b.b:ℝ)≤4*(b.N:ℝ)^2+(b.a:ℝ)*(b.N:ℝ)) := by
    rcases roots with hi|low
    · exact Or.inl (boundQ.trans (Rat.cast_le.mpr hi))
    · right;exact_mod_cast low
  exact neighbour_budget_impossible n0 nq j0 qp.le k0 quad tariff choice
    ((lower_sound inside a).trans al) (bu.le.trans (Expr.checkUpper_sound _ _ _ inside _ bv)) root
    (vu.trans (Expr.checkUpper_sound _ _ _ inside _ v)) (cu.trans (Expr.checkUpper_sound _ _ _ inside _ c))
    (by exact_mod_cast hp : (0:ℝ)<b.H) ((lower_sound inside H).trans hval.ge)
    (by exact_mod_cast dp : (0:ℝ)<b.d) ((lower_sound inside den).trans dval)
    ((lower_sound inside m).trans mval.le) boundQ (uu.trans (Expr.checkUpper_sound _ _ _ inside _ U))
    (by exact_mod_cast Up) ((lower_sound inside g).trans gl)
    (by exact_mod_cast strictA) (by exact_mod_cast strictB)

theorem quadratic_check_excludes {T x z i L cap P d : ℝ} (tp : 0≤T) (xp : 0<x) (xh : x<1/2)
    (box : Fin 11→QInterval) (inside : BoxContains box (prices T x z cap P d))
    (a b : ℚ) (ok : quadraticCheck box a b=true) : ¬NeighbourOuter T x z i L := by
  intro physical
  obtain ⟨n,J,n0,_,quad,_⟩:=physical
  obtain ⟨al,bu,_⟩:=quadratic_estimates (T:=T) (z:=z) (cap:=cap) (P:=P) (d:=d) xp xh
  simp only [quadraticCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨low,high,neg⟩:=ok
  exact neighbour_quadratic_impossible n0 (by linarith only [tp]) quad ((lower_sound inside low).trans al)
    (bu.le.trans (Expr.checkUpper_sound _ _ _ inside _ high)) (by exact_mod_cast neg)
end
end SparseHalfSuite.Cuts.NeighbourExpressions
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.marked_check_excludes
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.quadratic_check_excludes
