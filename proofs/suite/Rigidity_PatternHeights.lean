import Rigidity_PatternExhaustion
import Rigidity_ColourDegrees
open MeasureTheory Set Filter Finset
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def cyclicOffset (s : Fin 3→ℝ) (i : Fin 3) : ℝ :=
  if i=0 then 0 else if i=1 then s 0-(∑ j,s j)/3 else s 0+s 1-2*(∑ j,s j)/3

theorem cyclic_offset_step (s : Fin 3→ℝ) (i : Fin 3) :
    cyclicOffset s (i+1)-cyclicOffset s i=s i-(∑ j,s j)/3 := by
  let q:=(∑ j,s j)/3
  have a : cyclicOffset s 0=0 := by simp [cyclicOffset]
  have b : cyclicOffset s 1=s 0-q := by norm_num [cyclicOffset,q]
  have c : cyclicOffset s 2=s 0+s 1-2*q := by simp only [cyclicOffset,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_false,q];ring
  fin_cases i
  · change cyclicOffset s 1-cyclicOffset s 0=s 0-q;rw [b,a];ring
  · change cyclicOffset s 2-cyclicOffset s 1=s 1-q;rw [c,b];ring
  · change cyclicOffset s 0-cyclicOffset s 2=s 2-q;rw [a,c];dsimp [q];rw [Fin.sum_univ_three];ring

def pairScore (μ : Measure X) (W : X×X→ℝ) (F : Fin 3→Set X) (s : Fin 3→ℝ) (i : Fin 3) (x : X) :=
  degree (μ.restrict (F (i+1))) W x+μ.real (F i)+cyclicOffset s i

def pairHeight (μ : Measure X) (W : X×X→ℝ) (F : Fin 3→Set X) (s : Fin 3→ℝ) (i : Fin 3) (x : X) : ℤ :=
  ⌊pairScore μ W F s i x/((∑ j,s j)/3)⌋

theorem height_cell_measurable (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ} (wm : Measurable W)
    (F : Fin 3→Set X) (s : Fin 3→ℝ) (i : Fin 3) (k : ℤ) :
    MeasurableSet {x | pairHeight μ W F s i x=k} := by
  let f x:=pairScore μ W F s i x/((∑ j,s j)/3)
  have meas : Measurable f := (((measurable_degree _ wm).add measurable_const).add measurable_const).div_const _
  have eq : {x | pairHeight μ W F s i x=k}={x | (k:ℝ)≤f x}∩{x | f x<(k:ℝ)+1} := by
    ext x;exact Int.floor_eq_iff
  rw [eq];exact (measurableSet_le measurable_const meas).inter (measurableSet_lt meas measurable_const)

/-- Shifting the potential separately on the three colours spreads the
total strict decrease equally over all three arcs. Integer bins of that
width are therefore strict heights without choosing pointwise paths. -/
theorem oriented_pair_heights (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (F : Fin 3→Set X) (s : Fin 3→ℝ) (pos : 0<∑ i,s i)
    (localDegree : ∀ i,∀ᵐ x ∂μ,x∈F i →
      degree (μ.restrict (F (i+1))) W x+degree (μ.restrict (F (i+2))) W x=
        (∑ j,μ.real (F j))-2*μ.real (F i)+s i) :
    ∀ i,∀ᵐ p ∂(μ.prod μ),p.1∈F i → 0<W p →
      pairHeight μ W F s (i+1) p.2 < pairHeight μ W F s i p.1 := by
  intro i
  have sm : (∑ j,μ.real (F j))=μ.real (F i)+μ.real (F (i+1))+μ.real (F (i+2)) := by
    let f j:=μ.real (F j)
    change (∑ j,f j)=f i+f (i+1)+f (i+2)
    rw [Fin.sum_univ_three];fin_cases i
    · rfl
    · change _=f 1+f 2+f 0;ring
    · change _=f 2+f 0+f 1;ring
  have move:=cyclic_offset_step s i
  have shift : i+1+1=i+2 := (by decide : ∀ j : Fin 3,j+1+1=j+2) i
  filter_upwards [restricted_edge_degrees μ wm wb triangle (F (i+2)),Measure.quasiMeasurePreserving_fst.ae (localDegree i)] with p adj row
  intro hp edge
  have cost:=adj edge
  have score : pairScore μ W F s (i+1) p.2+(∑ j,s j)/3≤pairScore μ W F s i p.1 := by
    simp only [pairScore,shift];linarith only [row hp,cost,sm,move]
  have ep : 0<(∑ j,s j)/3 := by linarith
  let ε := (∑ j,s j)/3
  have bound : pairScore μ W F s (i+1) p.2/ε+1≤pairScore μ W F s i p.1/ε := by
    rw [←div_self (ne_of_gt ep),←add_div];exact div_le_div_of_nonneg_right score ep.le
  have ord:=Int.floor_mono bound
  rw [Int.floor_add_one] at ord
  exact Int.lt_of_add_one_le ord
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.cyclic_offset_step
#print axioms SparseHalfSuite.Graphon.height_cell_measurable
#print axioms SparseHalfSuite.Graphon.oriented_pair_heights
