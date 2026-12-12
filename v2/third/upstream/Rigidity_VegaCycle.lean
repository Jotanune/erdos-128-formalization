import Rigidity_VegaRegularizer
open Finset
namespace SparseHalfSuite.Graphon.Vega
noncomputable section

/-- On either side of the six-cycle, the three degree equations form the
matrix with off-diagonal entries one. Its inverse is one half of the sum
of the other two coordinates minus the coordinate itself. -/
theorem three_equations (u a : Fin 3→ℝ) (z : ℝ)
    (row : ∀ i,(∑ j,u j)-u i=a i-z) :
    (∑ i,|u i|)≤(3/2)*(∑ i,|a i|)+(3/2)*|z| := by
  have inv (i j k : Fin 3) (bal : (∑ t,u t)=u i+u j+u k) :
      u i=(a j+a k-a i-z)/2 := by linarith only [row i,row j,row k,bal]
  have tariff (i j k : Fin 3) (bal : (∑ t,u t)=u i+u j+u k) :
      |u i|≤(|a i|+|a j|+|a k|+|z|)/2 := by
    rw [inv i j k bal,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have r := abs_sub (a j+a k-a i) z
    have s := abs_sub (a j+a k) (a i)
    linarith only [r,s,abs_add_le (a j) (a k)]
  have sum := Fin.sum_univ_three u
  have first:=tariff 0 1 2 sum
  have second:=tariff 1 2 0 (by rw [sum];ring)
  have last:=tariff 2 0 1 (by rw [sum];ring)
  rw [Fin.sum_univ_three,Fin.sum_univ_three];linarith only [first,second,last]

theorem outer_projection (P Q R : Fin 3→ℝ) (x y ε : ℝ)
    (xn : 0≤x) (yn : 0≤y) (en : 0≤ε)
    (total : (∑ i,R i)+(∑ i,P i)+(∑ i,Q i)+x+y=1)
    (lowerP : ∀ i,1/3-ε≤R i+(∑ j,Q j)-Q i+x)
    (lowerQ : ∀ i,1/3-ε≤R i+(∑ j,P j)-P i+y) :
    let τ:=(1-3*(∑ i,R i))/6
    let V (i : Fin 3):=R i+τ
    (∑ i,|P i-V i|)+(∑ i,|Q i-V i|)≤3*(x+y)+18*ε := by
  intro τ V
  let a i:=R i+(∑ j,Q j)-Q i+x-1/3
  let b i:=R i+(∑ j,P j)-P i+y-1/3
  have mass : (∑ i,a i)+(∑ i,b i)=x+y := by
    dsimp [a,b];simp only [Fin.sum_univ_three] at total ⊢;linarith only [total]
  have tail (u : Fin 3→ℝ) (lo : ∀ i,-ε≤u i) : (∑ i,|u i|)≤(∑ i,u i)+6*ε := by
    have cap i : |u i|≤u i+2*ε := abs_le.mpr ⟨by linarith only [lo i],by linarith only [en]⟩
    simp only [Fin.sum_univ_three];linarith only [cap 0,cap 1,cap 2]
  have A:=tail a (fun i=>by dsimp [a];linarith only [lowerP i])
  have B:=tail b (fun i=>by dsimp [b];linarith only [lowerQ i])
  have sv : (∑ i,V i)=(∑ i,R i)+3*τ := by dsimp only [V];rw [Finset.sum_add_distrib];simp
  have p := three_equations (fun i=>P i-V i) b y (by
    intro i;rw [Finset.sum_sub_distrib,sv];dsimp only [V,b,τ];ring)
  have q := three_equations (fun i=>Q i-V i) a x (by
    intro i;rw [Finset.sum_sub_distrib,sv];dsimp only [V,a,τ];ring)
  rw [abs_of_nonneg yn] at p;rw [abs_of_nonneg xn] at q
  linarith only [p,q,A,B,mass]

end
end SparseHalfSuite.Graphon.Vega
#print axioms SparseHalfSuite.Graphon.Vega.three_equations
#print axioms SparseHalfSuite.Graphon.Vega.outer_projection
