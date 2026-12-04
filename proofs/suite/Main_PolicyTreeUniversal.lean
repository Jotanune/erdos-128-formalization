import Main_PolicyTreeLaw
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem leaf_lower_bound (g : Graph) (dirs : Array Vec) (bits : Array ℕ) (s : State) (x : ℕ→ℝ) (idx : ℕ)
    (truth : FaceState g s x) (good : g.valid=true) (bill : ℤ)
    (ok : R2Replay.tree g dirs bits s idx 0=some bill) : (bill:ℝ)/(R2Replay.scale:ℝ)≤cheaperComplement g x := by
  obtain ⟨e,leaf,code⟩:=leaf_decoder g dirs bits s idx bill ok
  unfold cheaperComplement;rw [←two_leaf_costs g s x truth e good leaf]
  let n:ℤ:=g.units.toList.sum
  have mass:=(valid_full_graph g good).1
  have pos : 0<4*n^2 := by dsimp [n];positivity
  have bound:= (Int.cast_le (R:=ℝ)).mpr (Int.ediv_mul_le ((e:ℤ)*R2Replay.scale) pos.ne')
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast] at bound
  rw [code]
  exact (div_le_div_iff₀ (by norm_num [R2Replay.scale]) (by positivity)).mpr bound

theorem all_tree_means (g : Graph) (dirs : Array Vec) (bits : Array ℕ) (good : g.valid=true)
    {rule : (s : State)→V (Fin s.active.size)→Prop} {idx fuel : ℕ} {s : State} {x : ℕ→ℝ} {M : ℝ} (law : TreeWith g dirs bits rule idx fuel s x M)
    (bill : ℤ) (ok : R2Replay.tree g dirs bits s idx fuel=some bill) : (bill:ℝ)/(R2Replay.scale:ℝ)≤M := by
  induction law generalizing bill with
  | leaf truth _=>exact leaf_lower_bound _ _ _ _ _ _ truth good _ ok
  | @fork idx fuel s l r x A B d τ σ truth _ enc zero pt ps left right plus minus ltree rtree il ir=>
    obtain ⟨l',r',a,b,la,rb,subA,subB,code⟩:=fork_decoder _ _ _ _ _ _ _ ok
    rw [left] at la;rw [right] at rb
    have leq:=Option.some.inj la;have req:=Option.some.inj rb
    subst l';subst r'
    have odds:=(physical_fork_odds g s l r x truth (valid_full_graph g good).1 _ d enc _ _ left right).1
    rw [←plus,←minus] at odds
    obtain ⟨rangeP,_⟩:=centred_chances τ σ pt ps
    rw [code]
    exact expectation_bill _ a b _ A B odds ⟨rangeP.1.le,rangeP.2.le⟩ (il a subA) (ir b subB)
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.leaf_lower_bound
#print axioms SparseHalfSuite.ReplayBounds.all_tree_means
