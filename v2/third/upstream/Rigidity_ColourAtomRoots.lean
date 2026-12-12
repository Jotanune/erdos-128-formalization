import Rigidity_ColourIndependent
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- A typical missing triangle can be chosen in the three tied parts. Each
pair of its vertices has exactly half the opposite part in common. -/
theorem atom_nonedge_roots (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (T : Fin 3→Set X)
    (tm : ∀ i, MeasurableSet (T i)) {m : ℝ} (mp : 0<m) (mass : ∀ i,μ.real (T i)=2*m)
    (deg : ∀ i j,i≠j → ∀ᵐ x ∂μ,x∈T i → degree (μ.restrict (T j)) W x=m)
    (bin : ∀ᵐ x ∂μ,∀ᵐ y ∂μ,W (x,y)=0 ∨ W (x,y)=1) :
    ∃ x y z, (stableSet μ W (neighbours W x) ∧ stableSet μ W (neighbours W y) ∧ stableSet μ W (neighbours W z)) ∧
    μ.real (T 2 ∩ (neighbours W x ∩ neighbours W y))=m ∧
    μ.real (T 1 ∩ (neighbours W x ∩ neighbours W z))=m ∧
    μ.real (T 0 ∩ (neighbours W y ∩ neighbours W z))=m := by
  let d i := degree (μ.restrict (T i)) W
  let M k x y := commonDegree (μ.restrict (T k)) W (x,y)
  let R (i j k : Fin 3) x y := x∈T i → y∈T j → W (x,y)=0 → M k x y=m
  have pair i j k (ij : i≠j) (ik : i≠k) (jk : j≠k) : ∀ᵐ x ∂μ,∀ᵐ y ∂μ,R i j k x y := by
    have common := saturated_cross_codegree μ wm wb sy tr (T j) (T k) (tm k) m (mass j) (deg k j jk.symm)
    filter_upwards [common,deg i j ij,deg i k ik] with x row b c
    by_cases xi : x∈T i
    · have law := (ae_restrict_iff' (tm j)).mp (row (b xi) (c xi))
      exact law.mono fun y v _ yj edge=>by simpa only [M,edge,sub_zero,mul_one] using v yj
    · exact Eventually.of_forall fun _ h _ _=>False.elim (xi h)
  let good x := stableSet μ W (neighbours W x) ∧ (∀ᵐ y ∂μ,W (x,y)=0 ∨ W (x,y)=1) ∧
    (x∈T 0 → d 1 x=m) ∧ (x∈T 0 → d 2 x=m) ∧ (x∈T 1 → d 2 x=m) ∧
    (∀ᵐ y ∂μ,R 0 1 2 x y) ∧ (∀ᵐ z ∂μ,R 0 2 1 x z) ∧ (∀ᵐ z ∂μ,R 1 2 0 x z)
  have ae : ∀ᵐ x ∂μ,good x := by
    filter_upwards [neighbours_stable μ wm wb tr,bin,deg 0 1 (by decide),deg 0 2 (by decide),deg 1 2 (by decide),
      pair 0 1 2 (by decide) (by decide) (by decide),pair 0 2 1 (by decide) (by decide) (by decide),
      pair 1 2 0 (by decide) (by decide) (by decide)] with x a b c e f g h j
    exact ⟨a,b,c,e,f,g,h,j⟩
  have mr u : MeasurableSet (neighbours W u) := measurable_prodMk_left (measurable_edges wm)
  have trace i x y (bx : ∀ᵐ z ∂μ,W (x,z)=0 ∨ W (x,z)=1) (by' : ∀ᵐ z ∂μ,W (y,z)=0 ∨ W (y,z)=1) :
      μ.real (T i ∩ (neighbours W x ∩ neighbours W y))=M i x y := by
    have z := binary_common_measure (μ.restrict (T i)) wm (ae_restrict_of_ae bx) (ae_restrict_of_ae by')
    change M i x y=(μ.restrict (T i)).real (neighbours W x ∩ neighbours W y) at z
    rw [measureReal_restrict_apply ((mr x).inter (mr y)),inter_comm] at z;exact z.symm
  obtain ⟨x,xt,rx,bx,x1,x2,_,xy,xc,_⟩ := typical_in_part μ (S:=T 0) (by rw [mass];linarith only [mp]) ae
  have xm := binary_row_measure (μ.restrict (T 1)) wm (ae_restrict_of_ae bx)
  change d 1 x=(μ.restrict (T 1)).real (neighbours W x) at xm
  rw [x1 xt,measureReal_restrict_apply (mr x),inter_comm] at xm
  have posY : 0<μ.real (T 1 \ neighbours W x) := by
    have eq := measureReal_diff_add_inter (μ:=μ) (s:=T 1) (mr x)
    rw [←xm,mass] at eq;linarith
  obtain ⟨y,yt,gy,pairXY⟩ := typical_in_part μ posY (ae.and xy)
  obtain ⟨ry,by',_,_,y2,_,_,yc⟩ := gy
  have zero {b e : X} (off : e∉neighbours W b) : W (b,e)=0 := le_antisymm (not_lt.mp off) (wb _).1
  have eqXY := pairXY xt yt.1 (zero yt.2)
  have posZ : 0<μ.real (T 2 \ (neighbours W x ∪ neighbours W y)) := by
    rw [uncovered_pair_mass μ wm _ _ _ m (mass 2) bx by' (x2 xt) (y2 yt.1) eqXY];exact mp
  obtain ⟨z,zt,gz,pairXZ,pairYZ⟩ := typical_in_part μ posZ (ae.and (xc.and yc))
  exact ⟨x,y,z,⟨rx,ry,gz.1⟩,(trace 2 x y bx by').trans eqXY,
    (trace 1 x z bx gz.2.1).trans (pairXZ xt zt.1 (zero (fun edge=>zt.2 (Or.inl edge)))),
    (trace 0 y z by' gz.2.1).trans (pairYZ yt.1 zt.1 (zero (fun edge=>zt.2 (Or.inr edge))))⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.atom_nonedge_roots
