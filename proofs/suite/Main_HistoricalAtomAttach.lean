import Main_DensityPurchasesPhysical
open Finset R3Spectral
namespace SparseHalfSuite.HeavyFibre
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

structure Context (K : M I) (w Z r : V I) (p A : ℝ) : Prop where
  positive : 0<A
  z0 : ∀ i,0≤Z i
  law : capacities r
  mass : (∑ i,Z i)=p
  room : ∀ i,Z i+A*r i≤w i
  independent : energy K Z=0
  separated : ∀ i j,0<Z i→0<r j→K i j=0

theorem attach {K : M I} (sy : symm K) {w Z r : V I} (hw : capacities w) {p A k : ℝ}
    (ctx : Context K w Z r p A) (g : V I) (box : ∀ i,0≤g i ∧ g i≤r i) (k0 : 0≤k) (k1 : k≤A)
    (half : p+k*(∑ i,g i)=1/2) : beta K w≤k^2*energy K g := by
  classical
  have ok : (fun i=>Z i+k*g i)∈halves w := by
    refine ⟨fun i=>⟨by linarith only [ctx.z0 i,mul_nonneg k0 (box i).1],?_⟩,?_⟩
    · exact (add_le_add_left (mul_le_mul k1 (box i).2 (box i).1 ctx.positive.le) _).trans (ctx.room i)
    · simpa only [sum_add_distrib,←mul_sum,ctx.mass] using half
  have no (i j : I) : Z i*(K i j*g j)=0 := by
    rcases (ctx.z0 i).eq_or_lt with z|z
    · simp [←z]
    rcases (box j).1.eq_or_lt with b|b
    · simp [←b]
    simp [ctx.separated i j z (b.trans_le (box j).2)]
  have cross : form K Z g=0:=by simp only [form,row,mul_sum,no,sum_const_zero]
  have e:=R4Rounding.splitCost K sy Z g 1 k
  change energy K (fun i=>1*Z i+k*g i)=1^2*energy K Z+k^2*energy K g+1*k*form K Z g at e
  exact (beta_le hw ok).trans_eq (by simpa only [one_mul,ctx.independent,cross,mul_zero,zero_add,add_zero] using e)

theorem uniform_bill {K : M I} (sy : symm K) {w Z r : V I} (hw : capacities w) {p h A : ℝ}
    (ctx : Context K w Z r p A) (p1 : p≤1/2) (h1 : h≤1/2) (all : A=1-p-h) :
    beta K w≤energy K r*(1/2-p)^2 := by
  have bill:=attach sy hw ctx r (fun i=>⟨ctx.law.1 i,le_rfl⟩) (sub_nonneg.mpr p1)
    (by linarith only [h1,all]) (by rw [ctx.law.2];ring)
  simpa only [mul_comm] using bill

theorem core_bills {K : M I} (sy : symm K) {w Z r : V I} (hw : capacities w) {p h A c : ℝ}
    (ctx : Context K w Z r p A) (_p0 : 0≤p) (p1 : p≤1/2) (h1 : h≤1/2) (mass : A=1-p-h)
    (cheap : beta K r≤c) :
    (h≤p → beta K w≤c*(1-2*p)^2) ∧
    (p<h → beta K w≤c*(1-2*h)^2+(h-p)*(energy K r)*A) := by
  classical
  obtain ⟨g,good,eg,_⟩:=optimum K ctx.law
  have price:=eg.le.trans cheap
  constructor
  · intro order
    have bill:=attach sy hw ctx g good.1 (show 0≤1-2*p by linarith) (by linarith only [order,mass])
      (by rw [good.2];ring)
    exact bill.trans (by nlinarith only [mul_le_mul_of_nonneg_left price (sq_nonneg (1-2*p))])
  intro order
  let l:=(h-p)/A
  have lp : 0≤l:=div_nonneg (sub_nonneg.mpr order.le) ctx.positive.le
  have lh : l≤1:=(div_le_one ctx.positive).mpr (by linarith)
  have link : l*A=h-p:=div_mul_cancel₀ _ ctx.positive.ne'
  let u i:=(1-l)*g i+l*r i
  let v i:=r i-(1-l)*g i
  have ubox i : 0≤u i ∧ u i≤r i := by
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr lh) (good.1 i).1) (mul_nonneg lp (ctx.law.1 i)),?_⟩
    dsimp [u];nlinarith only [mul_le_mul_of_nonneg_left (good.1 i).2 (sub_nonneg.mpr lh)]
  have vbox i : 0≤v i ∧ v i≤r i := by
    dsimp [v];constructor
    · nlinarith only [(good.1 i).2,mul_nonneg lp (good.1 i).1]
    · linarith only [mul_nonneg (sub_nonneg.mpr lh) (good.1 i).1]
  have halfu : p+A*(∑ i,u i)=1/2 := by dsimp [u];rw [sum_add_distrib,←mul_sum,←mul_sum,good.2,ctx.law.2];nlinarith only [link,mass]
  have halfv : p+A*(∑ i,v i)=1/2 := by dsimp [v];rw [sum_sub_distrib,←mul_sum,good.2,ctx.law.2];nlinarith only [link,mass]
  have b1:=attach sy hw ctx u ubox ctx.positive.le le_rfl halfu
  have b2:=attach sy hw ctx v vbox ctx.positive.le le_rfl halfv
  have pu:=R4Rounding.splitCost K sy g r (1-l) l
  have pv:=R4Rounding.splitCost K sy r g 1 (-(1-l))
  change energy K u=(1-l)^2*energy K g+l^2*energy K r+(1-l)*l*form K g r at pu
  change energy K (fun i=>1*r i+(-(1-l))*g i)=1^2*energy K r+(-(1-l))^2*energy K g+1*(-(1-l))*form K r g at pv
  rw [form_symm sy r g] at pv
  have vc : energy K v=energy K r+(1-l)^2*energy K g-(1-l)*form K g r := by
    rw [show (fun i=>1*r i+(-(1-l))*g i)=v by funext i;dsimp [v];ring] at pv
    rw [pv];ring
  rw [pu] at b1;rw [vc] at b2
  have mean : beta K w≤A^2*((1-l)^2*energy K g+l*energy K r) := by
    apply le_of_mul_le_mul_left (a:=1+l) _ (by linarith)
    nlinarith only [b1,mul_le_mul_of_nonneg_left b2 lp]
  have eq1 : A*(1-l)=1-2*h:=by nlinarith only [link,mass]
  have eq2 : A^2*l=(h-p)*A:=by linear_combination A*link
  calc
    _ ≤ _:=mean
    _ = (A*(1-l))^2*energy K g+(A^2*l)*energy K r:=by ring
    _ ≤ _:=by rw [eq1,eq2];nlinarith only [mul_le_mul_of_nonneg_left price (sq_nonneg (1-2*h))]

end
end SparseHalfSuite.HeavyFibre
#print axioms SparseHalfSuite.HeavyFibre.attach
#print axioms SparseHalfSuite.HeavyFibre.uniform_bill
#print axioms SparseHalfSuite.HeavyFibre.core_bills
