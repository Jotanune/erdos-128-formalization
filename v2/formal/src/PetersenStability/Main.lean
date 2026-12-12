import PetersenStability.Tight

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


/-- The deletion-cost inequality from the two scalar estimates, or from the
    sole metric estimate. The distance is the infimum over arbitrary real
    couplings, with independent draws and ordered pairs. -/
theorem finite_lambda (tf : TriangleFree G) (hw : Normalized w)
    (h : (cut G w≤3/100+η ∧ 1/50-η≤ beta G w) ∨ dOne G w≤1/100000000)
    {l : ℝ} (hl : 0≤l) (hu : l≤1/4) :
    beta G w - l*cut G w ≤ 1/50 - 3*l/100 - dOne G w/6000 := by
  have E : Nonempty (Seed G w) := by
    rcases h with ⟨hc,hb⟩|hd
    · exact recognize tf hw hc hb
    exact seed_close hw hd
  obtain ⟨u⟩:=E
  let p : Plan G w:=⟨u,tf,hw⟩
  linarith only [p.distance,p.interval hl hu,p.hole_nn]

/-- Uniform stability at deletion cost up to 3/100 + 2 * 10⁻¹⁴. -/
theorem finite_window (tf : TriangleFree G) (hw : Normalized w) (hc : cut G w≤3/100+η) :
    beta G w ≤ 1/50-min η (dOne G w/6000) := by
  rcases le_total (1/50-η) (beta G w) with hb|hb
  · have H:=finite_lambda tf hw (.inl ⟨hc,hb⟩) (l:=0) le_rfl (by norm_num)
    linarith only [H,min_le_right η (dOne G w/6000)]
  linarith only [hb,min_le_left η (dOne G w/6000)]

/-- The equality case on the same interval. The adjacency is prescribed
    exactly on the positive support. The map is to unordered pairs of 5
    symbols, via the bijection proved in PetersenCurve.identification. -/
theorem finite_equality (tf : TriangleFree G) (hw : Normalized w) (hc : cut G w≤3/100+η) :
    beta G w = 1/50 ↔
      ∃ π : V → Name, (∀ a, (∑ i,if π i=a then w i else 0)=1/10) ∧
        ∀ i j,0<w i → 0<w j → (G.Adj i j ↔ separate (label (π i)) (label (π j))) := by
  rw [←finite_petersen tf hw,finite_endpoint tf hw]
  constructor
  · intro hb
    obtain ⟨u⟩:=recognize tf hw hc (by rw [hb];norm_num [η])
    let p : Plan G w:=⟨u,tf,hw⟩
    exact p.tight_law hb.ge
  exact fun H=>(balanced_values tf hw H).2


end
end L128.PetersenStability
#check L128.PetersenStability.finite_lambda
#check L128.PetersenStability.finite_window
#check L128.PetersenStability.finite_equality
#print axioms L128.PetersenStability.finite_lambda
#print axioms L128.PetersenStability.finite_window
#print axioms L128.PetersenStability.finite_equality

