import Main_ForestArchiveEntire

namespace SparseHalfSuite.Cuts.Archive.Historical.Hybrid
open Forest Minimum PathStructure DegreeReduction FiniteRows

/-- Generic version of the archive union, passing both the threshold and the lower-root cover. -/
theorem arbitrary_threshold {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : R3Spectral.V I}
    (hw : capacities w) (bcl : R4Rounding.LargeCut (2/47))
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    {T : ℚ} (lo : bandBottom ≤ T) (hi : T ≤ bandTop)
    {tape : String} (s : UpperCover tape) (pass : s.full=true)
    (lowerRoot : ∃ l r, readForest tape=some (l,r) ∧
      AllLeaves (fun cell _=>MixedBox (T:ℝ) cell) (forestRoot false) (l.partition (forestRoot false))) :
      beta (matrixOf E) w < (T : ℝ) := by
  obtain ⟨l,r,decoded,bottom⟩ := lowerRoot
  have top := apply_mask r (forestRoot true) s.active T
    (by simpa only [UpperCover.full,decoded] using pass) (s.physical decoded lo hi)
  let trees : Bool→Partition ℕ := fun b=>if b then r.partition (forestRoot true) else l.partition (forestRoot false)
  have lowerBound : (4899/200000:ℚ) ≤ T := (by norm_num [bandBottom] : (4899/200000:ℚ)≤bandBottom).trans lo
  apply mixed_forest_closed_simplex sy ir tf hw bcl low high
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le.mpr lowerBound : ((4899/200000:ℚ):ℝ)≤T)) trees
  intro b
  cases b
  · exact bottom
  · exact top

/-- Both archives prove every rational threshold in the stated band for the identical
physical graph and the identical three published cut inputs. -/
theorem entire_band {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : R3Spectral.V I}
    (hw : capacities w) (bcl : R4Rounding.LargeCut (2/47))
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    {T : ℚ} (lo : bandBottom ≤ T) (hi : T ≤ bandTop) : beta (matrixOf E) w < (T : ℝ) := by
  apply arbitrary_threshold sy ir tf hw bcl low high lo hi Entire.allBooks Entire.full
  obtain ⟨l,r,h,_,_,covered⟩ := Historical.lower_root lo hi
  exact ⟨l,r,h,covered⟩

/-- Stronger than the stated record, already implied by the published uniform forest coverage. -/
theorem universal_endpoint {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : R3Spectral.V I}
    (hw : capacities w) (bcl : R4Rounding.LargeCut (2/47))
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (high : DensityCut (Set.Ioi (3197/10000)) (1/25)) :
    beta (matrixOf E) w < (49/2000:ℝ)-1/2^40 := by
  have result := entire_band sy ir tf hw bcl low high (T := bandBottom) le_rfl (by norm_num [bandBottom,bandTop])
  simpa only [bandBottom,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using result

theorem strict_gain : (49/2000:ℝ)-1/2^40 < (49/2000:ℝ)-1/2^7000000 := by
  have cmp := pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) (by decide : 40<7000000)
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) cmp) _

end SparseHalfSuite.Cuts.Archive.Historical.Hybrid

#print axioms SparseHalfSuite.Cuts.Archive.Historical.Hybrid.universal_endpoint
#print axioms SparseHalfSuite.Cuts.Archive.Historical.Hybrid.strict_gain
