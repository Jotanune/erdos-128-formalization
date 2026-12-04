import Main_ForestNeighbourBudget
namespace SparseHalfSuite.Cuts
noncomputable section

/-- Raising the interior cost and the allowed edge density together bounds the
charge to the negative degree moment, with the factor p/q preserved. -/
theorem neighbour_price_relaxation {T x i L j cap P : ℝ} (xp : 0<x) (xh : x<1/2)
    (ic : i≤cap) (edge : i+x*(1-x)*L≤P) :
    let y:=1-x
    let h:=x/y
    let p:=1/(2*y)
    let q:=1-p
    let μ:=j/y^2
    let t:=(T-(i-j))/(y^2*q)
    let tc:=(T-cap+j)/(y^2*q)
    let A:=(P-cap)/y^2
    tc≤t ∧ tc-A≤t-h*L ∧
      (h*L+μ-t-4*T*p^2)/p≤(A+μ-tc-4*T*p^2)/p := by
  intro y h p q μ t tc A
  have yp : 0<y := by dsimp [y];linarith
  have pp : 0<p := by dsimp [p];positivity
  have qp : 0<q := sub_pos.mpr ((div_lt_one (show 0<2*y by positivity)).mpr (by dsimp [y];linarith))
  have a : t-tc=(cap-i)/(y^2*q) := by dsimp [t,tc];ring
  have b : (t-h*L)-(tc-A)=((cap-i)*p/q+(P-(i+x*y*L)))/y^2 := by
    dsimp only [t,tc,h,A];field_simp [yp.ne',qp.ne'];dsimp only [q];ring
  have g : 0≤(cap-i)*p/q+(P-(i+x*y*L)) :=
    add_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr ic) pp.le) qp.le) (sub_nonneg.mpr edge)
  have f : 0≤(t-h*L)-(tc-A) := b ▸ div_nonneg g (sq_nonneg _)
  exact ⟨sub_nonneg.mp (a ▸ div_nonneg (sub_nonneg.mpr ic) (mul_nonneg (sq_nonneg _) qp.le)),
    sub_nonneg.mp f,div_le_div_of_nonneg_right (by linarith only [f]) pp.le⟩

theorem neighbour_cost_quantities {T x j : ℝ} (xp : 0<x) (xh : x<1/2) :
    let y:=1-x
    let p:=1/(2*y)
    let q:=1-p
    let μ:=j/y^2
    let s:=(μ-4*T*p^2)/q
    s=(j-T)/(y^2*q) ∧ s-2*μ=(μ*(1-2*q)-T/y^2)/q := by
  intro y p q μ s
  have yy : 0<y := by dsimp [y];linarith
  have qq : 0<q := sub_pos.mpr ((div_lt_one (show 0<2*y by positivity)).mpr (by dsimp [y];linarith))
  dsimp only [s,μ,p];constructor <;> field_simp [yy.ne',qq.ne'] <;> ring

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.neighbour_price_relaxation
#print axioms SparseHalfSuite.Cuts.neighbour_cost_quantities
