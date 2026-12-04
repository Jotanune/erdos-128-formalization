import RootCutIdentity
import PhysicalCheapSites
open Finset R3Spectral CheapCutTwoRoots
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem normalized_obstruction (A:M I) (w:V I) (S:Finset I) (p q:Law I) (tr:R4Sphere.TF A)
    {x r:ℝ} (wx:∀ v,shore w S v=x*p.w v) (wy:∀ v,shore w Sᶜ v=(1-x)*q.w v)
    (xlo:xl≤x) (xhi:x≤xh) (rlo:rl≤r) (rhi:r≤rh) (mass:E2 q A=r)
    (eps:q.E (fun z=>|degrees q A z-r|)≤epsCap) (L:lCap≤q.E (coverage p A))
    (floor:minCut ≤ insideCost A w S) (minimal:∀ Z,insideCost A w S ≤ insideCost A w Z) : False := by
  let D:=p.E (defect q A)
  let H:=biasH p q A
  let K:=E2 q (fun v z=>corr p.w (signF A) v z^2)
  have tri b v z : A b v*A b z*A v z=0 := by
    have h:=tr.triangle b v z
    rw [tr.symmetry z b] at h
    nlinarith only [h]
  have x0:0<x := lt_of_lt_of_le (by norm_num [xl]) xlo
  have y0:0<1-x := by dsimp [xh] at xhi;linarith
  have r0:0<r := lt_of_lt_of_le (by norm_num [rl]) rlo
  have D0:0≤D := p.nonneg (defect_positive q A tr.entries tri)
  obtain ⟨hb,db⟩:=bias_estimate p q A tr.symmetry tr.entries tri r0 mass eps
  have trK:=graph_trace p q A tr.symmetry tr.entries tri r0 mass eps
  change r*H≤D+2*epsCap at hb
  change D≤r*(1-2*q.E (coverage p A))+2*epsCap at db
  change 2*r-4*D-(8*D+epsCap)/r≤K at trK
  have L0:0≤1-2*lCap := by norm_num [lCap,xl,xh,T,epsCap,pCap,rl]
  have Db: D≤deficit := by
    have cmp:=mul_le_mul_of_nonneg_left (show 1-2*q.E (coverage p A)≤1-2*lCap by linarith only [L]) r0.le
    dsimp [deficit]
    linarith only [db,cmp,mul_le_mul_of_nonneg_right rhi L0]
  have H0:0≤H := p.nonneg fun a=>abs_nonneg _
  have rl0:0<rl := by norm_num [rl]
  have Hb:H≤hCap := by
    apply (le_div_iff₀ rl0).mpr
    nlinarith only [hb,Db,mul_le_mul_of_nonneg_right rlo H0]
  have term0:0≤8*D+epsCap := by dsimp [epsCap];linarith only [D0]
  have rat:(8*D+epsCap)/r≤(8*deficit+epsCap)/rl :=
    (div_le_div_of_nonneg_left term0 rl0 rlo).trans
      (div_le_div_of_nonneg_right (by linarith only [Db]) rl0.le)
  have Kb:normFloor≤K := by
    exact (sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left rlo (by norm_num : (0:ℝ)≤2))
      (mul_le_mul_of_nonneg_left Db (by norm_num : (0:ℝ)≤4))) rat).trans trK
  have cut:=cut_average_bound A w S p q tr.symmetry tr.entries tri x0 y0 wx wy minimal
  apply cut_contradiction floor (cut.trans _)
  have yhi:1-x≤1-xl := sub_le_sub_left xlo _
  have Xsq:=mul_le_mul xhi xhi x0.le (x0.le.trans xhi)
  have Ysq:=mul_le_mul yhi yhi y0.le (y0.le.trans yhi)
  have Xp:=mul_le_mul (show x^2≤xh^2 by nlinarith only [Xsq]) Hb H0 (sq_nonneg xh)
  have Yp:=mul_le_mul (show (1-x)^2≤(1-xl)^2 by nlinarith only [Ysq]) Db D0 (sq_nonneg _)
  have xy:=mul_le_mul xhi yhi y0.le (x0.le.trans xhi)
  have cap:0≤1+2*hCap-normFloor := by norm_num [hCap,normFloor,deficit,lCap,xl,xh,T,epsCap,pCap,rl,rh]
  have c1:=mul_le_mul_of_nonneg_left (show 1+2*H-K≤1+2*hCap-normFloor by linarith only [Hb,Kb]) (mul_nonneg x0.le y0.le)
  have c2:=mul_le_mul_of_nonneg_right xy cap
  change x^2*H/2+(1-x)^2*D/2+x*(1-x)*(1+2*H-K)/4≤newCut
  dsimp only [newCut]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right Xp (by norm_num)) (div_le_div_of_nonneg_right Yp (by norm_num))) (div_le_div_of_nonneg_right (c1.trans c2) (by norm_num))

theorem cheap_cut_below (E:I→I→Prop) [DecidableRel E] (sy:Symmetric E)
    (ir:Irreflexive E) (tf:TriangleFree E) {w:V I} (hw:capacities w)
    (S:Finset I) (cheap:insideCost (matrixOf E) w S≤1/25) :
    beta (matrixOf E) w < 23999999/1000000000 := by
  classical
  by_contra! h
  let A:=matrixOf E
  obtain ⟨Z,_,minZ⟩:=univ.exists_min_image (insideCost A w) (show (univ:Finset (Finset I)).Nonempty from ⟨S,mem_univ _⟩)
  have cmp (W:Finset I):insideCost A w Z ≤ insideCost A w W := minZ W (mem_univ _)
  have Zcheap := (cmp S).trans cheap
  have inside (W:Finset I):insideCost A w Wᶜ=insideCost A w W := by simp only [insideCost,compl_compl,add_comm]
  have finish (W:Finset I) (orient:value w W≤1/2) (wc:insideCost A w W≤1/25) (mi:∀ Z,insideCost A w W ≤ insideCost A w Z) : False := by
    obtain ⟨p,q,r,wx,wy,xlo,xhi,rlo,rhi,mass,eps,L,bill⟩:=physical_cheap_sites E sy ir tf hw W orient wc h
    exact normalized_obstruction (matrixOf E) w W p q (matrix_triangle E sy ir tf)
      wx wy xlo xhi rlo rhi mass eps L bill mi
  by_cases side:value w Z≤1/2
  · exact finish Z side Zcheap cmp
  · have total:value w Z+value w Zᶜ=1 := (sum_add_sum_compl Z w).trans hw.2
    exact finish Zᶜ (by linarith) ((inside Z) ▸ Zcheap) (fun W=>(inside Z).trans_le (cmp W))
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.cheap_cut_below

