import Main_ForestNeighbourExpressions
import Main_ForestNeighbourGeometry
namespace SparseHalfSuite.Cuts.NeighbourExpressions
open Forest ForestArithmetic QInterval
noncomputable section

def jHi (b : OuterRecord) (T : ℚ) : ℚ :=
  let v:=4*T*(1-b.xl)^2
  let u:=b.highJ T
  max ((1-b.zl)*v+b.zl*u) ((1-b.zh)*v+b.zh*u)

def priceBox (b : OuterRecord) (T : ℚ) : Fin 11→QInterval :=
  let ylo:=1-b.xh
  let yhi:=1-b.xl
  let pl:=(1/2)/yhi
  let pu:=(1/2)/ylo
  ![⟨ylo^2,yhi^2⟩,⟨b.xyLo,b.xyHi⟩,⟨pl,pu⟩,⟨1-pu,1-pl⟩,⟨b.xl/yhi,b.xh/ylo⟩,
    ⟨b.pureLow T,b.pureHigh T⟩,⟨b.corner T,jHi b T⟩,point b.ih,point (b.priceHi T),point T,point (b.denLo T)]

def regularBox (b : OuterRecord) (T : ℚ) : Prop :=
  0≤T ∧ 1/3≤b.xl ∧ b.xh<1/2 ∧ 0≤b.zl ∧ b.zh≤1 ∧ 0≤b.ll

instance (b : OuterRecord) (T : ℚ) : Decidable (regularBox b T) := by unfold regularBox;infer_instance

theorem jHi_cast (b : OuterRecord) (T : ℚ) : (jHi b T:ℝ)=cornerUpper T b.xl b.zl b.zh := by
  dsimp only [jHi,OuterRecord.highJ,cornerUpper];push_cast;simp only [cast_qEnvelope]

theorem basic_coordinate_bounds {x A B : ℝ} (pos : 0≤A) (ax : A≤x) (xb : x≤B) (small : B<1/2) :
    let y:=1-x
    (1-B)^2≤y^2 ∧ y^2≤(1-A)^2 ∧ A*(1-A)≤x*y ∧ x*y≤B*(1-B) ∧
    (1/2)/(1-A)≤1/(2*y) ∧ 1/(2*y)≤(1/2)/(1-B) ∧ A/(1-A)≤x/y ∧ x/y≤B/(1-B) := by
  intro y
  have b0 : 0<1-B := by linarith
  have yb : 1-B≤y := by dsimp [y];linarith
  have ya : y≤1-A := by dsimp [y];linarith
  have yp := b0.trans_le yb
  have qeq : 1/(2*y)=(1/2)/y := by ring
  refine ⟨pow_le_pow_left₀ b0.le yb 2,pow_le_pow_left₀ yp.le ya 2,?_,?_,?_,?_,?_,?_⟩
  · dsimp [y];nlinarith only [mul_nonneg (sub_nonneg.mpr ax) (show 0≤1-x-A by linarith only [ax,xb,small])]
  · dsimp [y];nlinarith only [mul_nonneg (sub_nonneg.mpr xb) (show 0≤1-x-B by linarith only [xb,small])]
  · rw [qeq];exact div_le_div₀ (by norm_num) le_rfl yp ya
  · rw [qeq];exact div_le_div₀ (by norm_num) le_rfl b0 yb
  · exact div_le_div₀ (pos.trans ax) ax yp ya
  · exact div_le_div₀ (pos.trans (ax.trans xb)) xb b0 yb

theorem energy_coordinate_bounds {T x z i L : ℝ} (b : OuterRecord) (u : ℚ) (eq : (u:ℝ)=T)
    (phys : ForestOuter T x z i L) (tp : 0≤T)
    (x₀ : 1/3≤(b.xl:ℝ)) (x₁ : (b.xl:ℝ)≤x) (x₂ : x≤b.xh) (x₃ : (b.xh:ℝ)<1/2)
    (z₀ : 0≤(b.zl:ℝ)) (z₁ : (b.zl:ℝ)≤z) (z₂ : z≤b.zh) (z₃ : (b.zh:ℝ)≤1) :
    let j:=shoreJ T x z
    let μ:=j/(1-x)^2
    (b.pureLow u:ℝ)≤μ ∧ μ≤b.pureHigh u ∧ (b.corner u:ℝ)≤j ∧ j≤jHi b u := by
  intro j μ
  have y0 : 0<1-(b.xh:ℝ) := by linarith
  have y1 : 0<1-x := by linarith
  have jm:=phys.2.2.2.1
  have jp : 0≤j := (mul_nonneg (show 0≤4*T by linarith) (sq_nonneg _)).trans jm
  obtain ⟨lc,uc⟩:=shore_energy_enclosure tp x₀ x₁ x₂ x₃.le (z₀.trans z₁) z₁ z₂ (z₂.trans z₃)
  rw [pure_low_cast,pure_high_cast,record_corner_cast,jHi_cast,eq]
  exact ⟨max_le ((le_div_iff₀ (pow_pos y1 2)).mpr jm)
      (div_le_div₀ jp lc (pow_pos y1 2) (pow_le_pow_left₀ y1.le (by linarith only [x₁]) 2)),
    div_le_div₀ (jp.trans uc) uc (pow_pos y0 2) (pow_le_pow_left₀ y0.le (by linarith only [x₂]) 2),lc,uc⟩
end
end SparseHalfSuite.Cuts.NeighbourExpressions
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.jHi_cast
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.basic_coordinate_bounds
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.energy_coordinate_bounds
