import R4_CompactRay
open Finset Filter Topology R3Spectral
namespace R4Sphere
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def sphereValue (A : M ι) (w : V ι) := sInf (gramCost A w '' corr)
theorem sphereValue_continuous (A : M ι) : Continuous (sphereValue A) := by
  apply IsCompact.continuous_sInf corr_compact
  change Continuous (fun v : V ι × M ι=>gramCost A v.1 v.2)
  unfold gramCost form row dotCost
  fun_prop
theorem valueAtMin (A : M ι) (w : V ι) {X : M ι} (hX : X∈corr) (opt : IsMinOn (gramCost A w) corr X) :
    sphereValue A w=gramCost A w X := by
  apply IsLeast.csInf_eq
  exact ⟨⟨X,hX,rfl⟩,by rintro _ ⟨Y,hY,rfl⟩;exact opt hY⟩
theorem normalizedRay (A : M ι) (tf : TF A) (c : ℝ) (ub : UnweightedSignlessBound c)
    (w : V ι) (hw : w∈stdSimplex ℝ ι) :
    ∃ z : V ι,mass w z=1 ∧ en A w z≤c := by
  obtain ⟨x,_,hpos,cheap⟩:=weightedGood A tf c ub w hw
  let k := (Real.sqrt (mass w x))⁻¹
  have inv : k^2=(mass w x)⁻¹:=by simp [k,inv_pow,Real.sq_sqrt hpos.le]
  have E:=en_scale A w x 1 k
  have M:=mass_scale w x 1 k
  simp only [one_mul,one_pow,mul_one,inv] at E M
  refine ⟨fun i=>k*x i,?_,?_⟩
  · rw [M,inv_mul_cancel₀ hpos.ne']
  · rw [E,←div_eq_inv_mul]
    apply (div_le_iff₀ hpos).mpr
    simpa [hw.2] using cheap

theorem sphereFromUnweighted (A : M ι) (tf : TF A) (c : ℝ) (ub : UnweightedSignlessBound c)
    (w : V ι) (hw : w∈stdSimplex ℝ ι) :
    ∃ X ∈ corr, IsMinOn (gramCost A w) corr X ∧ gramCost A w X≤c/2 := by
  classical
  have posW : ∃ i,0<w i:=by
    by_contra! h
    have z : ∀ i,w i=0:=fun i=>le_antisymm (h i) (hw.1 i)
    have :=hw.2;simp [z] at this
  obtain ⟨i0,_⟩:=posW
  obtain ⟨p,hp,lim⟩:=positiveRationalDensity w hw
  have near (n : ℕ) : sphereValue A (fun i=>(p n i:ℝ)/(∑ j,(p n j:ℝ)))≤c/2 := by
    let N:=∑ j,(p n j:ℝ)
    have pos (i) : 0<(p n i:ℝ):=by exact_mod_cast hp n i
    have hN : 0<N:=lt_of_lt_of_le (pos i0) (Finset.single_le_sum (fun j _=>(pos j).le) (Finset.mem_univ i0))
    let v : V ι:=fun i=>(p n i:ℝ)/N
    have hv : v∈stdSimplex ℝ ι:=by
      refine ⟨fun i=>(div_pos (pos i) hN).le,?_⟩
      simp only [v,div_eq_mul_inv,←Finset.sum_mul]
      exact mul_inv_cancel₀ hN.ne'
    obtain ⟨X,hX,opt,b⟩:=sharpSphere A tf.symmetry c (fun u hu=>normalizedRay A tf c ub u hu) v hv (fun i=>div_pos (pos i) hN)
    change sphereValue A v≤c/2
    rw [valueAtMin A v hX opt];exact b
  have finalBound:=le_of_tendsto ((sphereValue_continuous A).continuousAt.tendsto.comp lim) (Filter.Eventually.of_forall near)
  obtain ⟨X,hX,opt⟩:=minimum_exists A w
  exact ⟨X,hX,opt,(valueAtMin A w hX opt) ▸ finalBound⟩
theorem bclnv_spherical_bound (ext : UnweightedSignlessBound (15/94)) (A : M ι) (tf : TF A)
    (w : V ι) (hw : w∈stdSimplex ℝ ι) :
    ∃ X ∈ corr, IsMinOn (gramCost A w) corr X ∧ gramCost A w X≤15/188 := by
  simpa only [show (15/94:ℝ)/2=15/188 by norm_num] using sphereFromUnweighted A tf _ ext w hw
theorem ccz_spherical_bound (ext : UnweightedSignlessBound (7/50)) (A : M ι) (tf : TF A)
    (w : V ι) (hw : w∈stdSimplex ℝ ι) :
    ∃ X ∈ corr, IsMinOn (gramCost A w) corr X ∧ gramCost A w X≤7/100 := by
  simpa only [show (7/50:ℝ)/2=7/100 by norm_num] using sphereFromUnweighted A tf _ ext w hw
#print axioms sphereValue_continuous
#print axioms bclnv_spherical_bound
#print axioms ccz_spherical_bound
end
end R4Sphere
