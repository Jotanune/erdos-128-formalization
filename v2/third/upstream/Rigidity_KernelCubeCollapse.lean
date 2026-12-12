import Rigidity_KernelCubePrices
import Rigidity_KernelRecolour
import Rigidity_RestoreModels

open MeasureTheory Set Filter Finset R3Spectral
namespace SparseHalfSuite.Graphon
open CubePurchase FiniteCheck
noncomputable section
variable {X : Type} [MeasurableSpace X]

def present (odd : Bool) : Host → Bool := Sum.elim
  (fun i => (i.val ∈ [1,2,4,7]) == odd) (fun _ => true)

def petersenColour (odd : Bool) : Host → Fin 10 := fun s => ParityModel.label odd (match s with
  | .inl i => ([0,3,2,1,1,2,3,0] : List (Fin 10))[i.val]!
  | .inr j => ⟨4+j.val,by omega⟩)

def units (odd : Bool) (s : Host) : ℕ := if present odd s then 1 else 0

theorem collapse_table : (∀ odd i j, present odd i = true → present odd j = true →
    contact i j = Petersen.adjacent (petersenColour odd i) (petersenColour odd j)) ∧
    (∀ odd j, (∑ i : Host, if petersenColour odd i = j then units odd i else 0) = 1) := by decide

theorem compress_cube (μ : Measure X) [IsProbabilityMeasure μ] (c : X → Host)
    (hc : ∀ i, MeasurableSet (block c i)) {W : X × X → ℝ} (hm : Measurable W) (hw : ∀ p, W p ∈ Set.Icc 0 1)
    (dom : W ≤ᵐ[μ.prod μ] fun p => link (c p.1) (c p.2)) (beta : 1/50 ≤ kernelBeta μ W)
    (odd : Bool) (mass : ∀ i, partMass μ c i = (units odd i:ℝ)/10) :
    ∃ d : X → Fin 10, Measurable d ∧ partMass μ d = Regular.uniform (Fin 10) ∧
      W =ᵐ[μ.prod μ] fun p => realMatrix Petersen.adjacent (d p.1) (d p.2) := by
  letI : MeasurableSpace Host := ⊤
  let φ := petersenColour odd
  let d := φ ∘ c
  have mc : Measurable c := measurable_to_countable' hc
  have md : Measurable d := (measurable_of_countable φ).comp mc
  have w : partMass μ d = Regular.uniform (Fin 10) := by
    rw [show d = φ ∘ c from rfl,recolour_masses μ c hc φ]
    ext j
    have term (i : Host) : (if φ i=j then partMass μ c i else 0) =
        (((if φ i=j then units odd i else 0:ℕ):ℝ)/10) := by by_cases h : φ i=j <;> simp [h,mass]
    unfold push
    simp_rw [term]
    change (∑ i, (((if petersenColour odd i=j then units odd i else 0:ℕ):ℝ)/10)) = _
    rw [←sum_div,←Nat.cast_sum,collapse_table.2]
    norm_num [Regular.uniform,Regular.orderR]
  have ok : ∀ᵐ x ∂μ, present odd (c x) = true := by
    filter_upwards [positive_block_ae μ c] with x hx
    by_contra miss
    simp [mass,units,miss] at hx
  have bound : W ≤ᵐ[μ.prod μ] fun p => realMatrix Petersen.adjacent (d p.1) (d p.2) := by
    filter_upwards [dom,Measure.quasiMeasurePreserving_fst.ae ok,Measure.quasiMeasurePreserving_snd.ae ok] with p h a b
    simpa [link,collapse_table.1 odd _ _ a b,d,φ,realMatrix] using h
  exact ⟨d,md,w,restore_petersen μ d md w hm hw bound beta⟩

theorem measured_cube_petersen (μ : Measure X) [IsProbabilityMeasure μ] (c : X → Host)
    (hc : ∀ i, MeasurableSet (block c i)) (a : Fin 8 → ℝ) (mass : partMass μ c = room a)
    {W : X × X → ℝ} (hm : Measurable W) (hw : ∀ p, W p ∈ Set.Icc 0 1)
    (dom : W ≤ᵐ[μ.prod μ] fun p => link (c p.1) (c p.2))
    (alpha : ∀ S, stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50 ≤ kernelBeta μ W)
    (total : ∑ i,a i = 2/5) (x : Cube.bitX a = 0) (y : Cube.bitY a=0) (z : Cube.bitZ a=0) :
    ∃ d : X → Fin 10, Measurable d ∧ partMass μ d = Regular.uniform (Fin 10) ∧
      W =ᵐ[μ.prod μ] fun p => realMatrix Petersen.adjacent (d p.1) (d p.2) := by
  have pos (i : Fin 8) : 0 ≤ a i := by
    change 0 ≤ room a (.inl i);rw [←mass];exact ENNReal.toReal_nonneg
  obtain ⟨cap,bills⟩ := cube_constraints μ c hc a mass hm hw dom alpha beta
  obtain ⟨_,cases⟩ := parity_rigidity pos cap total (fun i _ => bills i) x y z
  rcases cases with ⟨_,h0,h3,h5,h6,h1,h2,h4,h7⟩ | ⟨_,h0,h3,h5,h6,h1,h2,h4,h7⟩
  · apply compress_cube μ c hc hm hw dom beta false
    rintro (i|k)
    · rw [mass];fin_cases i <;> norm_num [room,present,units] <;> assumption
    · rw [mass];norm_num [room,present,units]
  · apply compress_cube μ c hc hm hw dom beta true
    rintro (i|k)
    · rw [mass];fin_cases i <;> norm_num [room,present,units] <;> assumption
    · rw [mass];norm_num [room,present,units]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.collapse_table
#print axioms SparseHalfSuite.Graphon.compress_cube
#print axioms SparseHalfSuite.Graphon.measured_cube_petersen

