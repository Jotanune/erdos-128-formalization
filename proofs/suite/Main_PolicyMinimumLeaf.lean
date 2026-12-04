import Main_PolicyLowerEnergy
import Main_PolicyPhysicalWalk
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def oppositeUnits (g : Graph) (v : Array ℕ) :=
  (List.range v.size).toArray.map fun i=>2*g.units[i]!-v[i]!

theorem min_leaf_data (g : Graph) (s : State) (e : ℕ) (ok : R2Replay.minLeaf g s=some e) :
    s.active.size=1 ∧ (highUnits g s).sum≤g.units.toList.sum ∧
    e=min (R2Replay.energyNumer g (finalUnits g s)) (R2Replay.energyNumer g (oppositeUnits g (finalUnits g s))) := by
  let v:=(List.range g.units.size).toArray.map (fun i=>if s.high[i]! then 2*g.units[i]! else 0)
  have old : v=(highUnits g s).toArray := by simp [v,highUnits]
  unfold R2Replay.minLeaf at ok
  have limits:=(guard_prop _ _ _).mp ok
  have next:=(guard_prop _ _ _).mp limits.2
  obtain ⟨single,paid⟩ : s.active.size=1 ∧ v.toList.sum≤g.units.toList.sum := by
    have gates:=next.1
    simp only [Bool.and_eq_true,decide_eq_true_eq] at gates
    exact ⟨beq_iff_eq.mp limits.1,gates.1⟩
  have code := (Option.some.inj next.2).symm
  change e=min (R2Replay.energyNumer g (v.set! s.active[0]! (g.units.toList.sum-v.toList.sum)))
    (R2Replay.energyNumer g (oppositeUnits g (v.set! s.active[0]! (g.units.toList.sum-v.toList.sum)))) at code
  rw [old] at paid code;simp only [List.toList_toArray] at paid code
  exact ⟨single,paid,code⟩

theorem two_leaf_costs (g : Graph) (s : State) (x : ℕ→ℝ) (truth : FaceState g s x)
    (e : ℕ) (good : g.valid=true) (ok : R2Replay.minLeaf g s=some e) :
    (e:ℝ)/(4*(g.units.toList.sum:ℝ)^2)=
      min (SparseHalfSuite.energy (fullAdj g) (fun i=>x i.val)) (SparseHalfSuite.energy (fullAdj g) (fun i=>vertexWeight g i.val-x i.val)) := by
  obtain ⟨non,_,_,_⟩:=valid_full_graph g good
  obtain ⟨oneSite,paid,encoded⟩:=min_leaf_data g s e ok
  have matchSite:=single_site_vector g s x truth non oneSite paid
  let v:=finalUnits g s
  let c:=(2*(g.units.toList.sum:ℝ))⁻¹
  have size : v.size=g.units.size := by simp [v,finalUnits,highUnits,Array.set!]
  have zsize : (oppositeUnits g v).size=g.units.size := by simp [oppositeUnits,size]
  have cp : 0<c := by dsimp [c];exact inv_pos.mpr (mul_pos (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero non))
  have pos (i : Fin g.units.size) : x i.val≤vertexWeight g i.val := by
    by_cases active : i.val∈s.active.toList
    · exact (truth.free _ active).2.1.le
    · rw [truth.fixed _ i.isLt active]
      split
      · exact le_rfl
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have left (i : Fin g.units.size) : (v[i.val]!:ℝ)*c=x i.val := (matchSite _ i.isLt).symm
  have cap (i : Fin g.units.size) : ((2*g.units[i.val]!:ℕ):ℝ)*c=vertexWeight g i.val := by
    unfold vertexWeight;dsimp [c];push_cast;ring
  have mirror (i : Fin g.units.size) : ((oppositeUnits g v)[i.val]!:ℝ)*c=vertexWeight g i.val-x i.val := by
    have le : v[i.val]!≤2*g.units[i.val]! := by
      exact_mod_cast (mul_le_mul_iff_of_pos_right cp).mp ((left i) ▸ (cap i) ▸ pos i : (v[i.val]!:ℝ)*c≤((2*g.units[i.val]!:ℕ):ℝ)*c)
    have k : i.val<v.size := size.symm ▸ i.isLt
    have at_i : (oppositeUnits g v)[i.val]! = 2*g.units[i.val]!-v[i.val]! := by simp [oppositeUnits,getElem!_pos, k]
    rw [at_i,Nat.cast_sub le,sub_mul,cap,left]
  have lo:=lower_physical_energy g v size good c
  have hi:=lower_physical_energy g (oppositeUnits g v) zsize good c
  simp only [left] at lo;simp only [mirror] at hi
  have order (a b : ℝ) : min (a*c^2) (b*c^2)=(min a b)*c^2 := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_right h (sq_nonneg c))]
    · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_right h (sq_nonneg c))]
  rw [←lo,←hi,order,encoded,Nat.cast_min]
  change _/(4*(g.units.toList.sum:ℝ)^2)=_*((2*(g.units.toList.sum:ℝ))⁻¹)^2
  ring
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.min_leaf_data
#print axioms SparseHalfSuite.ReplayBounds.two_leaf_costs
