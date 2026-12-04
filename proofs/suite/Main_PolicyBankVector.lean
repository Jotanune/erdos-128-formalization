import Main_PolicyCorrectedProgram
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def ContainsTangent (v : Vec) : Prop := ∃ h : V (Fin v.size),VecTruth v h ∧ (∑ i,h i)=0

theorem packed_tangent {n : ℕ} (v : Vec) (d : V (Fin n)) (read : VecTruth v d) (zero : (∑ i,d i)=0) : ContainsTangent v := by
  refine ⟨_,resize_vector read.1.symm read,?_⟩
  rw [resize_sum,zero]

theorem empty_tangent : ContainsTangent #[] := by
  exact packed_tangent #[] (fun _ : Fin 0=>0) ⟨rfl,fun i=>Fin.elim0 i⟩ (by simp)

theorem padded_trial_tangent (p : Proposal) (N : ℤ) (gap : p.lam<p.alpha) :
    ContainsTangent ((trialVector p false).map fun a=>widen a (integerRadius N p.alpha p.lam)) := by
  let v:=trialVector p false
  let x:=anchored (trialCoords p)
  let r:=integerRadius N p.alpha p.lam
  have t:=tangent_trial p
  have root:=root_nonnegative N 0 1024 11
  have us : 0<unitScale := by norm_num [unitScale]
  have sg : 0<p.alpha-p.lam := sub_pos.mpr gap
  have upper:=integer_ceil (rootBound N 0 1024 11*unitScale) (p.alpha-p.lam) sg.ne'
  have sign : 0≤(r:ℝ) := (div_nonneg (by exact_mod_cast mul_nonneg root us.le) (by exact_mod_cast sg.le)).trans upper
  have data : VecTruth (v.map fun b=>widen b r) x := by
    refine ⟨by simpa only [Array.size_map] using t.1,?_⟩
    intro i
    have vi : i.val<v.size := t.1.symm ▸ i.isLt
    have close : |anchored (trialCoords p) i-anchored (trialCoords p) i|≤(r:ℝ)/scale := by simpa only [sub_self,abs_zero] using div_nonneg sign scale_pos.le
    have inside:=padded_box _ r (t.2 i) close
    change Encloses (widen (SpectralReplay.get v i.val) r) (x i) at inside
    simpa [SpectralReplay.get,widen,vi] using inside
  exact packed_tangent _ _ data (anchored_zero _)

theorem output_has_tangent (data : R2Replay.Data) (D : Array ℕ) (L : ℕ) (U : Array ℕ) (p : Proposal) (out : Vec)
    (ok : R2Replay.dir data D L U p=some out) : ContainsTangent out := by
  obtain ⟨size,pair|⟨pass,output⟩⟩:=corrected_pass data D L U p out ok
  · rw [pair.1];exact packed_tangent _ _ (pair_direction size).1 (pair_direction size).2
  · have all:=pass
    simp only [BranchData.pass,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at all
    rw [output];exact padded_trial_tangent p _ all.1.1.1.1.2
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.packed_tangent
#print axioms SparseHalfSuite.ReplayBounds.empty_tangent
#print axioms SparseHalfSuite.ReplayBounds.padded_trial_tangent
#print axioms SparseHalfSuite.ReplayBounds.output_has_tangent
