import Main_ForestPolynomialReader
import Main_ForestDirectTerminal
namespace SparseHalfSuite.Cuts.DirectPanels
open Forest ForestArithmetic NeighbourExpressions
noncomputable section

/-- The order on the tape is B,K,a,e,N. Only the first, second and fifth
entries multiply inequalities. The other two multiply centered identities. -/
structure Multipliers where
  B : ℚ
  K : ℚ
  a : ℚ
  e : ℚ
  N : ℚ

def Multipliers.realRow (w : Multipliers) : ForestRow:=⟨w.B,w.K,w.a,w.e,w.N⟩
def Multipliers.positive (w : Multipliers) : Prop:=0≤w.B ∧ 0≤w.K ∧ 0≤w.N

def dualSlope (z : CutAmounts) : ℝ:=(z.r/2-4*z.t*z.p^2)/z.q

theorem dual_slope_eq (z : CutAmounts) (yp : 0<z.y) : dualSlope z=z.s:=by
  unfold dualSlope CutAmounts.s CutAmounts.p
  congr 1;field_simp;ring

def allowance (o : ForestObservable) (w : ForestRow) (z : CutAmounts) : ℝ:=
  (match o with
   | .residual=>z.J-z.r*(1/2-z.L)
   | .absolute=>z.r*z.H)-w.B*(z.r*(dualSlope z-z.r))-w.K*(z.r/2)

def degreeReceipt (w : Multipliers) (o : ForestObservable) (z : CutAmounts) (cap : ℝ) : Prop:=
  w.realRow.degreeCover o z.r z.L z.q (4*z.t) z.p (dualSlope z) z.h (z.price cap) (z.slope cap)
    ((3673/10000)/z.y) (allowance o w.realRow z)

theorem archived_duals_sound (z : CutAmounts) (cap : ℝ) (left right : Multipliers) (h : 0<z.h)
    (lp : left.positive) (rp : right.positive)
    (lh : degreeReceipt left .residual z cap) (rh : degreeReceipt right .absolute z cap) :
    DualBounds z cap := by
  let a:=left.realRow
  let b:=right.realRow
  have pos (d : Multipliers) (ok : d.positive) :
      0≤d.realRow.B ∧ 0≤d.realRow.K ∧ 0≤d.realRow.N:=
    ⟨Rat.cast_nonneg.mpr ok.1,Rat.cast_nonneg.mpr ok.2.1,Rat.cast_nonneg.mpr ok.2.2⟩
  refine ⟨a,b,allowance .residual a z,allowance .absolute b z,?_,?_,?_,?_⟩
  · exact polynomial_row_sound a .residual _ _ _ _ _ _ _ _ _ _ _ h (pos _ lp) lh
  · exact polynomial_row_sound b .absolute _ _ _ _ _ _ _ _ _ _ _ h (pos _ rp) rh
  · change z.r*(1/2-z.L)+allowance .residual a z+a.B*(z.r*(dualSlope z-z.r))+a.K*(z.r/2)≤z.J
    unfold allowance;linarith
  · change allowance .absolute b z+b.B*(z.r*(dualSlope z-z.r))+b.K*(z.r/2)≤z.r*z.H
    unfold allowance;linarith

/-- Checked energy panels and the two polynomial comparisons are numerical
inputs, independent of the vertex set and of any choice of graph or half. -/
theorem archived_joint_terminal (b : OuterRecord) (d : PanelParameters) (left right : Multipliers) (fixed : Bool) (n : ℕ)
    (regular : regularBox b bandBottom) (zz : b.zl≤b.zh) (np : 0<n)
    (lp : left.positive) (rp : right.positive) (domain : panelChecked b d=true)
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
  obtain ⟨fit,dcap⟩:=panel_physical b d tlo xp xh edge cost inside domain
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
end
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.dual_slope_eq
#print axioms SparseHalfSuite.Cuts.DirectPanels.archived_duals_sound
#print axioms SparseHalfSuite.Cuts.DirectPanels.archived_joint_terminal
