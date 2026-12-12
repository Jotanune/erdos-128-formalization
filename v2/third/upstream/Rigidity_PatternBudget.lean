import Rigidity_PatternCount
import Rigidity_PatternEvents
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]

/-- Every residual colour gives a measurable independent set. Their total
mass bounds the mass of all patterns disjoint from a prescribed hub,
including the case in which the hub fibre itself is null. -/
theorem finite_hub_budget (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wb : ∀ p,0≤W p) (B : J→Set X) (stable : ∀ j,stableSet μ W (B j))
    (mass : ∀ j,μ.real (B j)=1/3) (alpha : kernelAlpha μ W=1/3)
    {m : ℕ} (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) {P : Finset J} (sz : P.card=m)
    {a b : J} (ab : a≠b) (ha : a∈P) (hb : b∈P) :
    μ.real {x | Disjoint (membershipPattern B x) P}≤1/3+μ.real (patternFibre B P) := by
  classical
  let C := (P.erase a).erase b
  have bc : b∉C := notMem_erase _ _
  have ac : a∉C := fun h=>notMem_erase _ _ (mem_of_mem_erase h)
  have hc : insert a (insert b C)=P := by
    have mem : b∈P.erase a := mem_erase.mpr ⟨ab.symm,hb⟩
    rw [show insert b C=P.erase a from insert_erase mem,insert_erase ha]
  have cc : (P.card:ℝ)=(C.card:ℝ)+2 := by
    have n : a∉insert b C := by simp [ab,ac]
    rw [←hc,card_insert_of_notMem n,card_insert_of_notMem bc];push_cast;ring
  let A (x : X) := membershipPattern B x
  let F (j : J) := {x : X | j∈CoverBudget.palette a b C (A x)}
  let U := {x : X | Disjoint (A x) P}
  let H := patternFibre B P
  have bm := fun j=>(stable j).1
  have fm (j : J) : MeasurableSet (F j) := measurable_pattern_event B bm (fun Q=>j∈CoverBudget.palette a b C Q)
  have um : MeasurableSet U := measurable_pattern_event B bm (fun Q=>Disjoint Q P)
  have hm : MeasurableSet H := measurable_patternFibre bm _
  have fcap (j : J) : μ.real (F j)≤1/3 := by
    rw [←alpha];apply independent_le_alpha
    apply intersecting_patterns_stable μ wb B stable cover (fun Q=>j∈CoverBudget.palette a b C Q)
    intro S T l r dis
    exact Finset.disjoint_left.mp (CoverBudget.palette_disjoint a b C dis) l r
  let G (j : J) (x : X) := (F j).indicator (fun _=>(1:ℝ)) x
  let K (j : J) (x : X) := (B j).indicator (fun _=>(1:ℝ)) x
  let one (S : Set X) (x : X) := S.indicator (fun _=>(1:ℝ)) x
  have gi (j : J) : Integrable (G j) μ := (integrable_const _).indicator (fm j)
  have ki (j : J) : Integrable (K j) μ := (integrable_const _).indicator (bm j)
  have cnt (S : Finset J) (f : J→Prop) [DecidablePred f] :
      ((S.filter f).card:ℝ)=∑ j∈S,if f j then (1:ℝ) else 0 := by rw [card_filter];push_cast;rfl
  have law : ∀ᵐ x ∂μ,(∑ j∈C,G j x)+1+one H x=(∑ j∈P,K j x)+one U x := by
    filter_upwards [(finite_pattern_cover μ B stable m cover).2.1] with x card
    have counts:=CoverBudget.palette_count ab ac bc (A x)
    dsimp only at counts;rw [hc] at counts
    have same : P⊆A x ↔ x∈H := by
      change P⊆A x ↔ A x=P
      exact ⟨fun h=>(Finset.eq_of_subset_of_card_le h (le_of_eq (card.trans sz.symm))).symm,fun h=>h ▸ Finset.Subset.rfl⟩
    have first : C.filter (fun j=>x∈F j)=CoverBudget.palette a b C (A x) := by
      ext j;rw [mem_filter];exact and_iff_right_of_imp (fun h=>CoverBudget.palette_subset a b C (A x) h)
    have second : P.filter (fun j=>x∈B j)=A x∩P := by ext j;simp [A,mem_membershipPattern,and_comm]
    have l := cnt C (fun j=>x∈F j);have r:=cnt P (fun j=>x∈B j)
    rw [first] at l;rw [second] at r
    have realCount := congrArg (fun n : ℕ=>(n:ℝ)) counts
    push_cast at realCount
    simp only [same] at realCount
    by_cases u : Disjoint (A x) P
    · have h : x∈U := u
      simpa only [one,G,K,Set.indicator_apply,l,r,if_pos h,if_pos u] using realCount
    · have h : x∉U := u
      simpa only [one,G,K,Set.indicator_apply,l,r,if_neg h,if_neg u] using realCount
  have integral := integral_congr_ae law
  have ig : Integrable (fun x=>(∑ j∈C,G j x)+1) μ := (integrable_finset_sum C (fun j _=>gi j)).add (integrable_const (1:ℝ))
  have ih : Integrable (one H) μ := (integrable_const (1:ℝ)).indicator hm
  have iu : Integrable (one U) μ := (integrable_const (1:ℝ)).indicator um
  rw [integral_add ig ih,
      integral_add (integrable_finset_sum C (fun j _=>gi j)) (integrable_const 1),
      integral_add (integrable_finset_sum P (fun j _=>ki j)) iu,
      integral_finset_sum _ (fun j _=>gi j),integral_finset_sum _ (fun j _=>ki j)] at integral
  simp only [one,G,K,integral_indicator_const _ hm,integral_indicator_const _ um,
    integral_indicator_const _ (fm _),integral_indicator_const _ (bm _),smul_eq_mul,mul_one,
    integral_const,mass,sum_const,nsmul_eq_mul] at integral
  rw [show μ.real (Set.univ : Set X)=1 by simp] at integral
  have cap := Finset.sum_le_sum (s:=C) (fun j _=>fcap j)
  simp only [sum_const,nsmul_eq_mul] at cap
  change μ.real U≤1/3+μ.real H
  linarith
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_hub_budget
