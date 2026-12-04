import Main_PolicyHybridWalk
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def rawLeafBill (g : Graph) (s : State) (a b : ℕ) : Bool:=
  decide (s.active.size=1 ∧ (highUnits g s).sum≤g.units.toList.sum ∧
    R2Replay.energyNumer g (finalUnits g s)*b=4*g.units.toList.sum^2*a)

theorem raw_leaf_price (g : Graph) (s : State) (x : ℕ→ℝ) (face : FaceState g s x)
    {a b : ℕ} (bp : 0<b) (good : g.valid=true) (bill : rawLeafBill g s a b=true) :
    graphCost g x=(a:ℝ)/b := by
  obtain ⟨single,paid,eq⟩:=of_decide_eq_true bill
  obtain ⟨non,_,_,_⟩:=valid_full_graph g good
  let v:=finalUnits g s
  let c:=(2*(g.units.toList.sum:ℝ))⁻¹
  have size : v.size=g.units.size := by simp [v,finalUnits,highUnits,Array.set!]
  have site (i : Fin g.units.size) : (v[i.val]!:ℝ)*c=x i.val :=
    (single_site_vector g s x face non single paid _ i.isLt).symm
  have energy:=lower_physical_energy g v size good c
  simp only [site] at energy
  change _=graphCost g x at energy
  rw [←energy]
  have numeric : (R2Replay.energyNumer g v:ℝ)*b=4*(g.units.toList.sum:ℝ)^2*a := by exact_mod_cast eq
  have nz : (g.units.toList.sum:ℝ)≠0:=by exact_mod_cast non
  have den : (b:ℝ)≠0:=by exact_mod_cast bp.ne'
  calc
    _ = (R2Replay.energyNumer g v:ℝ)/(4*(g.units.toList.sum:ℝ)^2) := by dsimp only [c];ring
    _ = _ := (div_eq_div_iff (by positivity) den).mpr (by linarith only [numeric])
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.raw_leaf_price
