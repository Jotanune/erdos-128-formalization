import Selection.Majority

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset
variable {k s : ℝ}

/-- The residual instance after scaling the desired quota to one. -/
structure UnitData (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) : Prop where
  hn : ∀ v,0 ≤ H v
  hm : ∑ v,H v=k
  hp : 0 < k
  hd : ∀ v, weightedDegree G H v ≤ 1
  he : 2*energy G H = k*s

theorem with_mean (hn : ∀ v,0 ≤ H v) (hm : ∑ v,H v=k)
    (hp : 0 < k) (hd : ∀ v,weightedDegree G H v ≤ 1) :
    ∃ s,UnitData G H k s :=
  ⟨2*energy G H/k,hn,hm,hp,hd,(mul_div_cancel₀ _ hp.ne').symm⟩

theorem UnitData.mean (h : UnitData G H k s) :
    ∑ v,H v*weightedDegree G H v=k*s := (weighted_degree_average G H).trans h.he

theorem UnitData.range (h : UnitData G H k s) : 0 ≤ s ∧ s ≤ 1 := by
  constructor
  · apply nonneg_of_mul_nonneg_right _ h.hp
    rw [←h.he]
    exact mul_nonneg (by norm_num) (energy_nonneg G h.hn)
  · apply le_of_mul_le_mul_left _ h.hp
    rw [←h.mean,mul_one]
    apply le_trans _ h.hm.le
    exact sum_le_sum fun v _=>mul_le_of_le_one_right (h.hn v) (h.hd v)

theorem UnitData.square (h : UnitData G H k s) :
    k*s^2 ≤ ∑ v,H v*weightedDegree G H v^2 := by
  have sq : 0 ≤ ∑ v,H v*(weightedDegree G H v-s)^2 :=
    sum_nonneg fun v _=>mul_nonneg (h.hn v) (sq_nonneg _)
  have he (v : V) :
      H v*(weightedDegree G H v-s)^2 =
        H v*weightedDegree G H v^2-2*s*(H v*weightedDegree G H v)+H v*s^2 := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,h.mean,h.hm] at sq
  linarith only [sq]

theorem UnitData.best (h : UnitData G H k s) :
    ∃ v, s^2+(s-weightedDegree G H v)/3 ≤ neighborSecondDegree G H v := by
  let f (v : V) := neighborSecondDegree G H v + weightedDegree G H v/3
  obtain ⟨v,hv⟩ := mass_max f h.hm h.hp
  have hle : ∑ u,H u*f u ≤ k*f v := by
    apply le_trans _ (congrArg (fun x=>x*f v) h.hm).le
    rw [sum_mul]
    exact sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (hv u) (h.hn u)
  simp only [f,mul_add,mul_div_assoc',sum_add_distrib,←sum_div,
    weighted_second_moment_identity,h.mean] at hle
  refine ⟨v,le_of_mul_le_mul_left ?_ h.hp⟩
  linarith only [hle,h.square]

theorem UnitData.parts (h : UnitData G H k s) (tf : TriangleFree G) :
    ∃ (A B : V→ℝ) (a : ℝ), Split G H A B a (k-a) ∧
      a ≤ 1 ∧ s^2+(s-a)/3 ≤ interaction G A B ∧ interaction G A B ≤ a := by
  obtain ⟨v,hv⟩ := h.best
  have hc := neigh_split tf h.hn h.hm v
  refine ⟨_,_,_,hc,h.hd v,?_,?_⟩
  · rw [hc.cross]
    simpa only [side,restricted,neighborSites,Set.mem_setOf,ite_mul,zero_mul,
      neighborSecondDegree] using hv
  · rw [hc.cross]
    apply le_trans _ hc.massA.le
    exact sum_le_sum fun u _=>mul_le_of_le_one_right (hc.left u) (h.hd u)

end
end L128.Selection
#print axioms L128.Selection.with_mean
#print axioms L128.Selection.UnitData.mean
#print axioms L128.Selection.UnitData.range
#print axioms L128.Selection.UnitData.square
#print axioms L128.Selection.UnitData.best
#print axioms L128.Selection.UnitData.parts
