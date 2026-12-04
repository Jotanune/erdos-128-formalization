import Main_ForestDirectCorEmpty
import Main_ForestDirectCorFast
import Main_ForestDirectCorPanel
import Main_ForestDirectDecode
import Main_ForestGlobalReader
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic NeighbourExpressions
noncomputable section

def emptyCheck (b : OuterRecord) (d : PanelParameters) (v : MomentWitness) (n : ℕ):Bool:=
  decide (regularBox b bandBottom ∧ b.zl≤b.zh ∧ 3/8≤b.xl ∧ 0<n) && obstructed v &&
  panelChecked b d && momentFields v b && upperOk v b d && decide (∀ k : Fin n,d.passes n k=true)

theorem empty_panel_terminal (b : OuterRecord) (d : PanelParameters) (v : MomentWitness) (n : ℕ)
    (test : emptyCheck b d v n=true) {T : ℚ} (lower : bandBottom≤T) (upper : T≤bandTop) :
    JointBox (T:ℝ) b.box := by
  intro x z i L point outer _
  dsimp only
  simp only [emptyCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at test
  obtain ⟨reg,zz,right,np,impossible,domain,moments,range,panels⟩:=test
  have regT : regularBox b T:=⟨reg.1.trans lower,reg.2⟩
  have inside:=entry_bounds b T lower upper regT zz point outer
  have inside:=matching_coordinates b lower upper point (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le.mpr right : (((3/8:ℚ):ℝ)≤(b.xl:ℝ)))) inside
  obtain ⟨xp,xh,ic,edge,_,jn,cost⟩:=physical_prices b T lower regT zz point outer
  let a:=cutAt T x z i L d.base.J d.base.bias d.base.dmax
  have tlo:(bandBottom:ℝ)≤T:=Rat.cast_le.mpr lower
  obtain ⟨fit,dcap⟩:=panel_physical b d tlo xp xh edge cost inside domain
  have scalar:=certified_moments b d v tlo xp xh ic edge jn inside moments
  have grid:=rational_degree_grid d a fit n np panels
  have equality: a.i=i:=(cut_fields b d.base.J d.base.bias d.base.dmax xp xh (z:=z) (i:=i) (L:=L) (T:=T)).1
  have rows:DirectBounds a i:=by
    intro m phys
    obtain ⟨lo,hi⟩:=certified_upper b d v inside range scalar phys
    exact (empty_moment v a scalar lo hi phys impossible).elim
  have inner : JointGridCover x (1-x) T (2*(shoreJ T x z/(1-x)^2)) (i-shoreJ T x z) L (i+x*(1-x)*L):=by
    refine ⟨d.base.J,d.base.bias,d.base.dmax,3673/20000,i,equality.le,dcap,by norm_num [markedAmounts],?_,?_,fit.room,Or.inr rows,grid⟩
    · exact fit.sPos.trans_le fit.sMin
    · exact fit.pure.trans_le fit.rMin
  rw [show 2*shoreJ (T:ℝ) x z/(1-x)^2=2*(shoreJ (T:ℝ) x z/(1-x)^2) by ring]
  exact inner

def emptyFast (row : DirectRow):Bool:=
  let b:=row.region
  let d:=row.panel
  let v:=row.moment
  let n:=row.pieces
  let f:=fast b (prepared b)
  decide (regularBox b bandBottom ∧ b.zl≤b.zh ∧ 3/8≤b.xl ∧ 0<n) && obstructed v &&
    fastPanel f b d && fastMoments f v b && fastRange f v b d && decide (∀ k : Fin n,d.passes n k=true)

def anyAccepts (r : DirectRow):Bool:=fastAccepts r || emptyFast r

def finalTable (s : String) (size : ℕ):Bool:=
  match readDirectTable s with
  | none=>false
  | some rows=>decide (rows.length=size) && rows.all anyAccepts

theorem certificate_leaf (r : DirectRow) (h : anyAccepts r=true) {T : ℚ}
    (lo : bandBottom≤T) (hi : T≤bandTop):JointBox (T:ℝ) r.region.box:=by
  simp only [anyAccepts,Bool.or_eq_true] at h
  rcases h with normal|empty
  · rw [fast_agrees] at normal
    exact direct_panel_terminal r.region r.panel r.moment r.pieces normal lo hi
  · dsimp only [emptyFast] at empty
    rw [funext (cached_bounds r.region)] at empty
    exact empty_panel_terminal r.region r.panel r.moment r.pieces empty lo hi

theorem table_leaf {s : String} {count : ℕ} (h : finalTable s count=true)
    {rows : List DirectRow} (encoded : readDirectTable s=some rows) {r : DirectRow} (member : r∈rows)
    {b : Box} (inside : BoxWithin b r.region.box) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) :
    JointBox (T:ℝ) b:=by
  have good : rows.all anyAccepts=true:=(show rows.length=count ∧ rows.all anyAccepts=true by simpa [finalTable,encoded] using h).2
  have terminal:=certificate_leaf r (List.all_eq_true.mp good r member) lo hi
  intro x z i L fit outer pure
  exact terminal x z i L (inherits_box inside fit) outer pure

end
end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.empty_panel_terminal
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.certificate_leaf
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.table_leaf
