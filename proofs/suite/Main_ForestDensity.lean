import Main_DensityClones
import Main_SmallCutPhysical
open Finset Filter Topology R3Spectral R4Sphere R4Rounding
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction Deletion
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem real_density_cut (A : M ι) (tf : TF A) (c : ℝ) {guard : Set ℝ}
    (isOpen : IsOpen guard) (ext : DensityCut guard c)
    (w : V ι) (hw : capacities w) (here : 2*cost A w∈guard) : HasSplit A c w := by
  classical
  obtain ⟨p,hp,limit⟩:=positiveRationalDensity w hw
  have someSite : ∃ i,0<w i:=by
    by_contra! h
    have z : ∀ i,w i=0:=fun i=>le_antisymm (h i) (hw.1 i)
    have :=hw.2;simp [z] at this
  obtain ⟨i0,_⟩:=someSite
  let K : Set (V ι):=Set.Icc (fun _=>0) (fun _=>1)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let D : Set (V ι × V ι):={u | (∀ i,u.2 i≤u.1 i) ∧ cost A u.2 + cost A (fun i=>u.1 i-u.2 i)≤c}
  have closed : IsClosed D:=by
    have eq : D=(⋂ i,{u : V ι × V ι| u.2 i≤u.1 i}) ∩ {u | cost A u.2+cost A (fun i=>u.1 i-u.2 i)≤c}:=by ext;simp [D]
    rw [eq];apply IsClosed.inter
    · apply isClosed_iInter;intro i;apply isClosed_le <;> fun_prop
    · unfold cost form row;apply isClosed_le <;> fun_prop
  let F:= (fun u : V ι × K=>(u.1,u.2.val)) ⁻¹' D
  have hf : IsClosed F:=closed.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hz:=isClosedMap_fst_of_compactSpace _ hf
  have continuousDensity : Continuous (fun v : V ι=>2*cost A v) := by unfold cost form row;fun_prop
  have within := (continuousDensity.continuousAt.tendsto.comp limit) (isOpen.mem_nhds here)
  have near : ∀ᶠ n : ℕ in atTop, (fun i=>(p n i:ℝ)/(∑ j,(p n j:ℝ)))∈Prod.fst '' F:=by
    filter_upwards [within] with n hn
    obtain ⟨s,box,cheap⟩:=integer_density_cut A tf c ext (p n) ⟨i0,hp n i0⟩ hn
    have cap (i) : (p n i:ℝ)/(∑ j,(p n j:ℝ))≤1 := (div_le_one (lt_of_lt_of_le (by exact_mod_cast hp n i0) (Finset.single_le_sum (fun j _=>Nat.cast_nonneg (p n j)) (Finset.mem_univ i0)))).mpr (Finset.single_le_sum (fun j _=>Nat.cast_nonneg (p n j)) (Finset.mem_univ _))
    exact ⟨(_,⟨s,fun i=>(box i).1,fun i=>(box i).2.trans (cap i)⟩),⟨fun i=>(box i).2,cheap⟩,rfl⟩
  obtain ⟨⟨_,s⟩,⟨bound,cheap⟩,rfl⟩:=hz.mem_of_tendsto limit near
  exact ⟨s.val,fun i=>⟨s.property.1 i,bound i⟩,cheap⟩

theorem forest_density_band (E : ι→ι→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) {w : V ι} (hw : capacities w)
    (published : DiscreteCompletion) {guard : Set ℝ} (openBand : IsOpen guard)
    (ext : DensityCut guard (1/25)) (bad : 3/125<beta (matrixOf E) w) :
    2*cost (matrixOf E) w ∉ guard := by
  intro inside
  let A := matrixOf E
  have tr := matrix_triangle E sy ir tf
  obtain ⟨S,_,cut,m⟩ := minimum_from_split A tr hw (real_density_cut A tr _ openBand ext w hw inside)
  have small : value w S≤1/2 := by simpa [shore,value] using m
  exact bad.not_ge (one_twenty_fifth_cut E sy ir tf published hw S small cut)

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.real_density_cut
#print axioms SparseHalfSuite.Cuts.forest_density_band
