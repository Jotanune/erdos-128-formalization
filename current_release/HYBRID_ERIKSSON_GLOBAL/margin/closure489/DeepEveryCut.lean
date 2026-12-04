import DeepCap
open Finset R3Spectral
namespace SparseHalfSuite.Cuts.DeepWedge
open Minimum PathStructure DegreeReduction FiniteRows
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}
noncomputable section

/-- External numerical inputs correspond to the four separate regional papers and their exact audits. -/
def minimumShore (E : I→I→Prop) [DecidableRel E] (w : V I) (S : Finset I) : Prop :=
  value w S≤1/2 ∧ ∀ U, insideCost (matrixOf E) w S≤ insideCost (matrixOf E) w U

abbrev lowerBill : ℝ := 6111/250000
structure FourRegionalPrices (E : I→I→Prop) [DecidableRel E] (w : V I) : Prop where
  exterior : ∀ S, minimumShore E w S → 1/25< insideCost (matrixOf E) w S →
    (value w S≤3/8 ∨ 23/50≤value w S) → beta (matrixOf E) w<lowerBill
  upperMass : ∀ S, minimumShore E w S → 1/25< insideCost (matrixOf E) w S →
    (∀ U, minimumShore E w U → 3/8<value w U ∧ value w U<23/50) →
    4339/10000≤value w S → beta (matrixOf E) w<lowerBill
  lowDensity : ∀ S, minimumShore E w S → 1/25< insideCost (matrixOf E) w S →
    (∀ U, minimumShore E w U → 3/8<value w U ∧ value w U<4339/10000) →
    energy (matrixOf E) w≤151/1000 → beta (matrixOf E) w<lowerBill
  oblique : ∀ S, minimumShore E w S → 1/25< insideCost (matrixOf E) w S →
    (∀ U, minimumShore E w U → 3/8<value w U ∧ value w U<4339/10000) →
    151/1000<energy (matrixOf E) w →
    insideCost (matrixOf E) w S+3/20*(energy (matrixOf E) w-151/1000)≤2/47 →
    beta (matrixOf E) w<lowerBill

/-- On the input graph, get inequalities for *every* cut, even cuts constructed using six roots. -/
theorem every_cut (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (bcl : R4Rounding.LargeCut (2/47))
    (bclHi : DensityCut (Set.Ioi (3197/10000)) (1/25)) (price : FourRegionalPrices E w)
    (bad : lowerBill≤beta (matrixOf E) w) :
    (151/500<2*energy (matrixOf E) w ∧ 2*energy (matrixOf E) w≤3197/10000) ∧
    (∀ A, Independent E A → value w A<3677/10000) ∧
    ∀ U, 411/10000< insideCost (matrixOf E) w U ∧
      2/47< insideCost (matrixOf E) w U+3/20*(energy (matrixOf E) w-151/1000) := by
  let A:=matrixOf E
  obtain ⟨S,cl,_,sm⟩:=minimum_from_unweighted A (Deletion.matrix_triangle E sy ir tf) hw bcl
  have minS : minimumShore E w S:=⟨by simpa [value,shore] using sm,cl⟩
  have floor (U) (h:minimumShore E w U) : 1/25< insideCost A w U := by
    by_contra! contra
    have q := one_twenty_fifth_cut E sy ir tf Completion.discrete_completion_proved hw U h.1 contra
    change 6111/250000≤beta A w at bad
    change beta A w≤3/125 at q
    linarith only [q,bad]
  have ext (U) (h:minimumShore E w U) : 3/8<value w U ∧ value w U<23/50 := by
    constructor
    · by_contra! contra
      exact bad.not_gt (price.exterior U h (floor U h) (Or.inl contra))
    · by_contra! contra
      exact bad.not_gt (price.exterior U h (floor U h) (Or.inr contra))
  have masses (U) (h:minimumShore E w U) : 3/8<value w U ∧ value w U<4339/10000 := by
    refine ⟨(ext U h).1,?_⟩
    by_contra! contra
    exact bad.not_gt (price.upperMass U h (floor U h) ext contra)
  have low : 151/1000<energy A w := by
    by_contra! contra
    exact bad.not_gt (price.lowDensity S minS (floor S minS) masses contra)
  have slope : 2/47< insideCost A w S+3/20*(energy A w-151/1000) := by
    by_contra! contra
    exact bad.not_gt (price.oblique S minS (floor S minS) masses low contra)
  have high := Completion.deep_density_upper sy ir tf hw bclHi bad
  change 2*energy A w≤3197/10000 at high
  refine ⟨⟨by linarith only [low],high⟩,Completion.deep_independent_cap sy ir tf hw bad,?_⟩
  intro U
  have c := cl U
  exact ⟨by change 411/10000< insideCost A w U;linarith only [c,slope,high],by change _< insideCost A w U+_;linarith only [c,slope]⟩
end
end SparseHalfSuite.Cuts.DeepWedge
#print axioms SparseHalfSuite.Cuts.DeepWedge.every_cut


