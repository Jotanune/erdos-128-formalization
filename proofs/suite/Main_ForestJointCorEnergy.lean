import Main_ForestDirectCorFast
import Main_ForestCenteredTerminal
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic NeighbourExpressions DegreeTape

theorem joint_correlated_energy (b : OuterRecord) (d : PanelParameters) (left right : Multipliers) (fixed : Bool) (n : ℕ)
    (regular : regularBox b bandBottom) (zz : b.zl≤b.zh) (np : 0<n) (side : (3/8:ℝ)≤b.xl)
    (lp : left.positive) (rp : right.positive) (domain : fastPanel (fast b (prepared b)) b d=true)
    (panels : ∀ k : Fin n,d.passes n k=true) {T : ℚ} (lower : bandBottom≤T) (upper : T≤bandTop)
    (polys : ∀ x z i L,InBox (coord4 x z i L) b.box →
      BoxContains (baseBox b) (entries b T x z i L) →
      let cut:=cutAt T x z i L d.base.J d.base.bias d.base.dmax
      let price:=if fixed then (b.ih:ℝ) else i
      degreeReceipt left .residual cut price ∧ degreeReceipt right .absolute cut price) : JointBox (T:ℝ) b.box := by
  intro x z i L hit phys _
  let cut:=cutAt T x z i L d.base.J d.base.bias d.base.dmax
  let price:=if fixed then (b.ih:ℝ) else i
  have regT : regularBox b T:=⟨regular.1.trans lower,regular.2⟩
  have inside:=entry_bounds b T lower upper regT zz hit phys
  obtain ⟨xp,xh,_,edge,_,_,cost⟩:=physical_prices b T lower regT zz hit phys
  have tlo:(bandBottom:ℝ)≤T:=Rat.cast_le.mpr lower
  have realInputs:=matching_coordinates b lower upper hit side inside
  rw [funext (cached_bounds b)] at domain
  obtain ⟨fit,dcap⟩:=Correlated.panel_physical b d tlo xp xh edge cost realInputs domain
  have grid:=rational_degree_grid d cut fit n np panels
  have equality : cut.i=i:=(cut_fields b d.base.J d.base.bias d.base.dmax xp xh (z:=z) (i:=i) (L:=L) (T:=T)).1
  have budget : cut.i≤price:=by
    rw [equality];cases fixed
    · exact le_rfl
    · exact (hit 2).2
  obtain ⟨sm,lg⟩:=polys x z i L hit inside
  have h : 0<cut.h:=div_pos xp (by change 0<1-x;linarith only [xh])
  have rows:=archived_duals_sound cut price left right h lp rp sm lg
  have inner : JointGridCover x (1-x) T (2*(shoreJ T x z/(1-x)^2)) (i-shoreJ T x z) L (i+x*(1-x)*L):=by
    refine ⟨d.base.J,d.base.bias,d.base.dmax,3673/20000,price,budget,dcap,by norm_num [markedAmounts],?_,?_,fit.room,Or.inl rows,grid⟩
    · exact fit.sPos.trans_le fit.sMin
    · exact fit.pure.trans_le fit.rMin
  dsimp only
  rw [show 2*shoreJ (T:ℝ) x z/(1-x)^2=2*(shoreJ (T:ℝ) x z/(1-x)^2) by ring]
  exact inner
end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.joint_correlated_energy
