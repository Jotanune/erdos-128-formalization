import Rigidity_KernelTwoCells
import Rigidity_KernelTraceReps

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- The diagonal of the four-cell table is chosen after observing its mass.
Both inequalities in the chosen diagonal concern purchases in the original kernel. -/
theorem exterior_pair_bound (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    {A : Set X} (ind : stableSet μ W A) (mass : μ.real A = 2/5)
    (alpha : ∀ S, stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50 ≤ kernelBeta μ W)
    (low : ∀ᵐ x ∂(μ.restrict Aᶜ), 1/5 ≤ (μ.restrict A).real (Prod.mk x ⁻¹' edges W))
    (a b : Trace (μ.restrict A)) (am : traceMass _ a = 1/5) (bm : traceMass _ b = 1/5)
    (ne : a ≠ b) (other : b ≠ flipTrace _ a) :
    let F := flipTrace (μ.restrict A)
    let w := fibreWeight (μ.restrict Aᶜ) (sectionTrace (μ.restrict A) (measurable_edges hm))
    (w a + w (F a)) + (w b + w (F b)) ≤ 2/5 := by
  let ν := μ.restrict A
  let F := flipTrace ν
  let w := fibreWeight (μ.restrict Aᶜ) (sectionTrace ν (measurable_edges hm))
  change (w a + w (F a)) + (w b + w (F b)) ≤ 2/5
  obtain ⟨s,sa,rs,ms⟩ := inside_rep μ ind.1 a
  obtain ⟨t,ta,rt,mt⟩ := inside_rep μ ind.1 b
  rw [am] at ms
  rw [bm] at mt
  let cp := traceComplement ind.1
  let p : Bool → MeasSet X := fun i => if i then cp s else s
  let q : Bool → MeasSet X := fun j => if j then cp t else t
  have ps (i : Bool) : (p i).val ⊆ A := by cases i;exact sa;exact diff_subset
  have qs (i : Bool) : (q i).val ⊆ A := by cases i;exact ta;exact diff_subset
  have pm (i : Bool) : μ.real (p i).val = 1/5 := by
    cases i
    · exact ms
    · change μ.real (A \ s.val) = 1/5
      rw [measureReal_diff sa s.property,mass,ms];norm_num
  have qm (i : Bool) : μ.real (q i).val = 1/5 := by
    cases i
    · exact mt
    · change μ.real (A \ t.val) = 1/5
      rw [measureReal_diff ta t.property,mass,mt];norm_num
  have pf : traceOf ν (cp s) = F a := (relative_flip μ ind.1 s).trans (congrArg F rs)
  have qf : traceOf ν (cp t) = F b := (relative_flip μ ind.1 t).trans (congrArg F rt)
  have inv := flip_involution ν
  have diff : a ≠ F b := fun eq => other ((inv b).symm.trans (congrArg F eq.symm))
  have distinct (i j : Bool) : traceOf ν (p i) ≠ traceOf ν (q j) := by
    cases i <;> cases j <;> simp only [p,q,Bool.false_eq_true,if_false,if_true,rs,rt,pf,qf]
    · rwa [rs,rt]
    · rwa [rs]
    · rw [rt];exact Ne.symm other
    · exact inv.injective.ne ne
  have flip (i : Bool) : F (traceOf ν (p i)) = traceOf ν (p (!i)) := by
    cases i
    · exact (congrArg F rs).trans pf.symm
    · exact ((congrArg F pf).trans (inv a)).trans rs.symm
  have buy (i j : Bool) (z : 1/10 ≤ μ.real ((p i).val ∩ (q j).val)) :
      w (traceOf ν (p i)) + w (traceOf ν (q j)) ≤ 1/5 := by
    have nonpartner : traceOf ν (q j) ≠ F (traceOf ν (p i)) := by rw [flip]; exact Ne.symm (distinct (!i) j)
    have bill := diagonal_purchase μ hm hw sy ht ind mass alpha beta low (p i) (q j)
      (ps i) (qs j) (pm i) (qm j) (distinct i j) nonpartner z
    rwa [outside_weight,outside_weight] at bill
  have grid := trace_grid μ s t sa ta mass ms mt
  have dd : (cp s).val ∩ (cp t).val = A \ (s.val ∪ t.val) := by ext x; change (_ ∧ _) ↔ _; simp [cp,traceComplement];tauto
  have sd : s.val ∩ (cp t).val = s.val \ t.val := by ext x; change (_ ∧ _) ↔ _; exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sa h.1,h.2⟩⟩
  have ds : (cp s).val ∩ t.val = t.val \ s.val := by ext x; change (_ ∧ _) ↔ _; exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ta h.1,h.2⟩,h.1⟩⟩
  by_cases z : 1/10 ≤ μ.real (s.val ∩ t.val)
  · have x := buy false false z
    have y := buy true true (by change 1/10 ≤ μ.real ((cp s).val ∩ (cp t).val); rwa [dd,grid.1])
    change w (traceOf ν s) + w (traceOf ν t) ≤ _ at x
    change w (traceOf ν (cp s)) + w (traceOf ν (cp t)) ≤ _ at y
    rw [rs,rt] at x;rw [pf,qf] at y;linarith
  · have x := buy false true (by change 1/10 ≤ μ.real (s.val ∩ (cp t).val); rw [sd,grid.2.1];linarith)
    have y := buy true false (by change 1/10 ≤ μ.real ((cp s).val ∩ t.val); rw [ds,grid.2.2];linarith)
    change w (traceOf ν s) + w (traceOf ν (cp t)) ≤ _ at x
    change w (traceOf ν (cp s)) + w (traceOf ν t) ≤ _ at y
    rw [rs,qf] at x;rw [pf,rt] at y;linarith

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.exterior_pair_bound

