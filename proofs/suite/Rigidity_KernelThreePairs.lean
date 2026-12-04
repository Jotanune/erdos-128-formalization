import Rigidity_KernelCubeMarginals
import Rigidity_KernelCubeEdges
import Rigidity_KernelCubeCollapse

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
open CubePurchase FiniteCheck
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem three_petersen (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    {A : Set X} (ind : stableSet μ W A) (mass : μ.real A = 2/5)
    (alpha : ∀ S, stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50 ≤ kernelBeta μ W)
    (low : ∀ᵐ x ∂(μ.restrict Aᶜ), 1/5 ≤ (μ.restrict A).real (Prod.mk x ⁻¹' edges W))
    (e : Fin 3 ⊕ Fin 3 ≃ pairedRows (μ.restrict Aᶜ) (sectionTrace (μ.restrict A) (measurable_edges hm)) (flipTrace _))
    (pair : ∀ i, (e (.inr i)).val = flipTrace _ (e (.inl i)).val)
    (weights : ∀ j, fibreWeight (μ.restrict Aᶜ) (sectionTrace (μ.restrict A) (measurable_edges hm)) (e j).val = 1/10) :
    ∃ d : X → Fin 10, Measurable d ∧ partMass μ d = Regular.uniform (Fin 10) ∧
      W =ᵐ[μ.prod μ] fun p => realMatrix Petersen.adjacent (d p.1) (d p.2) := by
  let ν := μ.restrict Aᶜ
  let r := sectionTrace (μ.restrict A) (measurable_edges hm)
  let F := flipTrace (μ.restrict A)
  let P := pairedRows ν r F
  let K := partitionLabel A r P e
  have hr := measurable_fibre (μ.restrict A) (measurable_edges hm)
  have region := paired_kernel μ hm hw ht A mass low
  have hK := measurable_partition A ind.1 r hr P region.2.1 e
  have core : block K coreLabel = A := (partition_core A r P e).1
  have price (j) : fibreWeight (μ.restrict Aᶜ) r (e j).val = 1/10 := weights j
  have sizes : partMass μ K = sideValues (2/5) (partMass μ K restLabel) (fun _ => 1/10) (fun _ => 1/10) := by
    have m := partition_weights μ A r hr P e
    rw [mass] at m
    exact m.trans (congrArg₂ (sideValues (2/5) (partMass μ K restLabel))
      (funext fun j => price (.inl j)) (funext fun j => price (.inr j)))
  have mt := total_shores μ K hK sizes (hasSum_fintype _).summable (hasSum_fintype _).summable
  have rest : partMass μ K restLabel=0 := by
    simp [tsum_fintype] at mt
    linarith
  have ex (j) : partMass μ K (outsideLabel j)=1/10 := by rw [sizes];cases j <;> rfl
  choose s sub rep ms using fun i : Fin 3 => inside_rep μ ind.1 (e (.inl i)).val
  have sz (i) : μ.real (s i).val = 1/5 := (ms i).trans (paired_trace_mass μ hm A mass low (e (.inl i)).property)
  let w := wordMap s
  let c := fun x => narrow (w x) (K x)
  obtain ⟨hc,masses,tot,bx,by',bz⟩ := cube_marginals μ K hK core mass rest ex s sub sz
  have ext : W ≤ᵐ[μ.prod μ] fun p => matchingBill (K p.1) (K p.2) := by
    apply partition_dominates μ hm hw A ind.1 r hr P region.2.1 e F (flip_involution _) pair
    filter_upwards [exterior_edges μ hm hw ht A mass low,region.2.2] with x edges no
    by_cases inP : r x ∈ P
    · exact edges.mono fun _ h edge => ⟨inP,(h edge).1⟩
    · exact (no inP).mono fun _ h edge => False.elim (h edge)
  have gate (i) : ∀ᵐ p ∂(μ.prod μ), K p.1=outsideLabel i → K p.2=coreLabel → 0 < W p →
      bitHit (w p.2) (sideNumber i) = true := by
    have label (x) (tag : K x=outsideLabel i) : x ∈ Aᶜ ∧ r x = (e i).val := by
      have h : x ∈ {y | partitionLabel A r P e y=outsideLabel i} := tag
      rwa [partition_sides] at h
    have inside (y) (h : K y=coreLabel) : y ∈ A := core ▸ (show y ∈ block K coreLabel from h)
    cases i with
    | inl j =>
      filter_upwards [fibre_gate μ hm ind.1 (s j)] with p g
      intro hx hy edge
      obtain ⟨out,id⟩ := label _ hx
      rw [lookup_sides.2.2.1]
      exact (word_bits s _ j).mpr (g ⟨out,id.trans (rep j).symm⟩ (inside _ hy) edge)
    | inr j =>
      let t := traceComplement ind.1 (s j)
      have ft : traceOf (μ.restrict A) t = (e (.inr j)).val :=
        (relative_flip μ ind.1 (s j)).trans ((congrArg F (rep j)).trans (pair j).symm)
      filter_upwards [fibre_gate μ hm ind.1 t] with p g
      intro hx hy edge
      obtain ⟨out,id⟩ := label _ hx
      have miss := (g ⟨out,id.trans ft.symm⟩ (inside _ hy) edge).2
      rw [lookup_sides.2.2.2]
      have h : bitAt (w p.2) j ≠ true := fun b => miss ((word_bits s _ j).mp b)
      cases f : bitAt (w p.2) j
      · rfl
      · exact False.elim (h f)
  exact measured_cube_petersen μ c hc _ masses hm hw (cube_dominance μ hw sy ind K core rest w ext gate)
    alpha beta tot bx by' bz

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.three_petersen

