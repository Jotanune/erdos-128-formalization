import PetersenCurve.Upper

/- Ordered first variations at an attaining physical half. No perturbation
of the graph, no approximation in the capacity and no differentiation. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

variable {f g : V → ℝ} {a c T b : ℝ} {i j : V}

theorem on_supp (hw : ∀ i, 0 ≤ w i) (h : ∀ i, 0<w i → f i=g i) :
    ∑ i,w i*f i = ∑ i,w i*g i := by
  apply sum_congr rfl
  intro i _
  rcases (hw i).eq_or_lt with he|hi
  · rw [←he,zero_mul,zero_mul]
  · rw [h i hi]

theorem zero_on_supp (hw : ∀ i, 0 ≤ w i) (h : ∀ i, 0<w i → 0≤f i)
    (hs : ∑ i,w i*f i ≤ 0) (hi : 0<w i) : f i=0 := by
  have H (v : V) (_ : v ∈ univ) : 0≤w v*f v := by
    rcases (hw v).eq_or_lt with e|e
    · rw [←e,zero_mul]
    exact mul_nonneg e.le (h v e)
  exact le_antisymm (nonpos_of_mul_nonpos_right
      ((single_le_sum H (mem_univ i)).trans hs) hi) (h i hi)

theorem deg_zero (hf : ∀ v, 0≤f v) (he : energy G f=0) (hi : 0<f i) :
    weightedDegree G f i=0 := by
  apply zero_on_supp hf _ _ hi
  · intro j _
    apply sum_nonneg
    intro v _
    split_ifs
    · exact hf v
    exact le_rfl
  rw [weighted_degree_average,he,mul_zero]

theorem no_link (hf : ∀ v, 0≤f v) (he : energy G f=0) (hi : 0<f i) (hj : 0<f j) :
    ¬ G.Adj i j := by
  intro l
  have hp (v : V) (_ : v ∈ univ) : 0 ≤ (if G.Adj i v then f v else 0) := by
    split_ifs
    · exact hf v
    exact le_rfl
  have hh : (if G.Adj i j then f j else 0) ≤ weightedDegree G f i :=
    single_le_sum hp (mem_univ j)
  rw [if_pos l,deg_zero hf he hi] at hh
  exact hj.not_ge hh

theorem deg_affine (G : SimpleGraph V) (f g : V → ℝ) (c : ℝ) (i : V) :
    weightedDegree G (fun v => f v+c*g v) i =
      weightedDegree G f i + c*weightedDegree G g i := by
  unfold weightedDegree
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro v _
  split_ifs <;> simp

theorem first_order (H : NoCheapHalf G w T) (hf : PhysicalHalf w f)
    (he : energy G f=T) (hi : 0<f i) (hj : f j<w j) :
    weightedDegree G f i ≤ weightedDegree G f j := by
  let e := min (f i) (w j-f j)
  have ep : 0<e := lt_min hi (sub_pos.mpr hj)
  have ei : e≤f i := min_le_left _ _
  have ej : e≤w j-f j := min_le_right _ _
  let g := addAt f i (-e)
  have hg (v : V) : 0≤g v ∧ g v≤f v := by
    by_cases h : v=i
    · subst v
      simp only [g,addAt,singleMass,if_true]
      constructor <;> linarith
    simp [g,addAt,singleMass,h,(hf.1 v).1]
  have h : PhysicalHalf w (addAt g j e) := by
    constructor
    · intro v
      refine ⟨(hg v).1.trans (addAt_ge _ _ _ ep.le _),?_⟩
      by_cases h : v=j
      · subst v
        simp only [addAt,singleMass,if_true]
        linarith only [ej,(hg j).2]
      simp only [addAt,singleMass,if_neg h,add_zero]
      exact (hg v).2.trans (hf.1 v).2
    rw [sum_addAt,show ∑ i,g i=1/2+ -e from
        (sum_addAt f i (-e)).trans (by rw [hf.2])]
    ring
  have m := H _ h
  rw [energy_addAt,show energy G g = T+ -e*weightedDegree G f i from
        (energy_addAt G _ _ _).trans (by rw [he])] at m
  apply le_trans _ (degree_monotone_vector G (fun v => (hg v).2) j)
  apply (mul_le_mul_left ep).mp
  linarith only [m]

/-- Every partial uniform purchase of an independent part at exact cost
forces all of its marginal prices to agree with their weighted mean. -/
theorem buy_constant (H : NoCheapHalf G w T)
    (hX : ∀ v,0 ≤ X v) (hA : ∀ v,0 ≤ A v) (hC : ∀v,X v+A v ≤ w v)
    (hm : ∑ v,A v=a) (hp : 0<a) (hb : 0<b) (hl : b<a)
    (hf : (∑ i,X i)+b=1/2)
    (eX : energy G X=0) (eA : energy G A=0)
    (hK : interaction G X A=a*c) (hT : T=b*c)
    (hi : 0<A i) : weightedDegree G X i = c := by
  let F v := X v+(b/a)*A v
  have p := div_pos hb hp
  have u := (div_lt_one hp).mpr hl
  have h : PhysicalHalf w F := by
    refine ⟨fun v => ⟨add_nonneg (hX v) (mul_nonneg p.le (hA v)),?_⟩,?_⟩
    · exact (add_le_add le_rfl (mul_le_of_le_one_left (hA v) u.le)).trans (hC v)
    unfold F
    rw [sum_add_distrib,←mul_sum,hm,div_mul_cancel₀ _ hp.ne',hf]
  have he : energy G F=T := by
    unfold F
    rw [energy_affine,eA,eX,hK,hT]
    field_simp
    ring
  have hd {v : V} (hv : 0<A v) : weightedDegree G F v = weightedDegree G X v := by
    unfold F
    rw [deg_affine,deg_zero hA eA hv,mul_zero,add_zero]
  have step {v u' : V} (hv : 0<A v) (hu : 0<A u') :
      weightedDegree G X v ≤ weightedDegree G X u' := by
    rw [←hd hv,←hd hu]
    exact first_order H h he (add_pos_of_nonneg_of_pos (hX v) (mul_pos p hv))
      ((add_lt_add_left (mul_lt_of_lt_one_left hu u) (X u')).trans_le (hC u'))
  have eq := on_supp (g:=fun _ => weightedDegree G X i)
    (f:=weightedDegree G X) hA (fun v hv => le_antisymm (step hv hi) (step hi hv))
  rw [←interaction_eq_degree_sum,←sum_mul,hK,hm] at eq
  exact mul_left_cancel₀ hp.ne' eq.symm

end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.first_order
#print axioms L128.PetersenCurve.buy_constant

