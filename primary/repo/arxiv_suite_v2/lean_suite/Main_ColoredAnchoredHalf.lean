import Main_ColoredPairPrices
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem scaled_profile_cost (A : M I) (w : V I) (hw : capacities w) (a : V I)
    (box : ∀ i,0≤a i ∧ a i≤1) (room : 1/2≤average w a) {T : ℝ} (bad : T≤beta A w) :
    4*T*(average w a)^2≤energy A (fun i=>w i*a i) := by
  let m:=average w a
  let g i:=w i*a i
  have mp : 0<m:=lt_of_lt_of_le (by norm_num) room
  have scale : 0≤1/(2*m) ∧ 1/(2*m)≤1:=⟨by positivity,(div_le_one (by positivity)).mpr (by linarith only [room,show average w a=m from rfl])⟩
  have hg (i : I) : 0≤g i ∧ g i≤w i:=⟨mul_nonneg (hw.1 i) (box i).1,mul_le_of_le_one_right (hw.1 i) (box i).2⟩
  have physical : (fun i=>(1/(2*m))*g i)∈halves w:=by
    refine ⟨fun i=>⟨mul_nonneg scale.1 (hg i).1,(mul_le_of_le_one_left (hg i).1 scale.2).trans (hg i).2⟩,?_⟩
    rw [←mul_sum,show (∑ i,g i)=m from rfl];field_simp;ring
  have price:=bad.trans (beta_le hw physical)
  rw [energy,R4Rounding.costScale] at price
  change T≤(1/(2*m))^2*energy A g at price
  rw [div_pow,one_pow,one_div_mul_eq_div] at price
  have hpos : 0<(2*m)^2:=by positivity
  have fee:=(le_div_iff₀ hpos).mp price
  change 4*T*m^2≤energy A g
  nlinarith only [fee]

theorem root_half_row (A : M I) (w : V I) (hw : capacities w) {T : ℝ} (bad : T≤beta A w)
    {n : ℕ} (a : (Fin n→I)→V I) (box : ∀ u i,0≤a u i ∧ a u i≤1) (room : ∀ u,1/2≤average w (a u))
    (mark : V (Fin n→I)) (non : ∀ u,0≤mark u) :
    let price u i j:=(A i j/2-4*T)*a u i*a u j
    0≤average (sample w (n+2)) (fun v=>mark (dropSite (dropSite v))*
      price (dropSite (dropSite v)) (v (Fin.last n).castSucc) (v (Fin.last (n+1)))) := by
  intro price
  apply marked_last_pair w hw mark non price
  intro u
  let a':=a u
  have split : (fun p : I×I=>price u p.1 p.2)=
      (fun p=>(1/2:ℝ)*edgePrice A a' a' p)-(fun p=>(4*T)*independentProduct a' a' p):=by
    funext p;dsimp only [price,Pi.sub_apply,edgePrice,independentProduct,a'];ring
  rw [split,map_sub,avg_scale,avg_scale,edge_price_mean,independent_mean]
  have budget:=scaled_profile_cost A w hw a' (box u) (room u) bad
  change 0≤(1/2)*form A (fun i=>w i*a' i) (fun i=>w i*a' i)-4*T*(average w a'*average w a')
  unfold energy R4Rounding.cost at budget;linarith only [budget]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.scaled_profile_cost
#print axioms SparseHalfSuite.ColoredCuts.root_half_row
