import GlobalDensityBridge
open Finset R3Spectral R4Sphere R4Rounding
namespace SparseHalfSuite.Cuts.GlobalDensityBridge
open Minimum PathStructure DegreeReduction FiniteRows
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The two clauses of BCL Theorem 1.2(b,c), with twice the edge count
and twice the number of unordered pairs. -/
def PrintedBCL : Prop := ∃ n0 : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] (A : M I), TF A →
  n0 ≤ Fintype.card I →
  (2*cost A (fun _=>1) ≤ (2486/10000:ℝ)*Fintype.card I*((Fintype.card I:ℝ)-1) ∨
    (3197/10000:ℝ)*Fintype.card I*((Fintype.card I:ℝ)-1) ≤ 2*cost A (fun _=>1)) →
  ∃ k : I → Bool, cost A (fun i=>if k i then 1 else 0)+cost A (fun i=>if k i then 0 else 1)
    ≤ (1/25:ℝ)*(Fintype.card I)^2

theorem upper_from_printed (pub : PrintedBCL) : DensityCut (Set.Ioi (3197/10000)) (1/25) := by
  obtain ⟨n0,h⟩:=pub
  refine ⟨max n0 2,?_⟩
  intro V _ _ A tf n inside
  apply h V A tf ((le_max_left _ _).trans n)
  right
  have two : 2≤Fintype.card V := (le_max_right _ _).trans n
  have pos : (0:ℝ)<Fintype.card V := by exact_mod_cast (show 0<Fintype.card V by omega)
  change 3197/10000<2*cost A (fun _=>1)/(Fintype.card V:ℝ)^2 at inside
  have bound := (lt_div_iff₀ (sq_pos_of_pos pos)).mp inside
  nlinarith only [bound,pos]

/-- The low-density normalization requires a buffer inside the open interval. -/
theorem smaller_low_from_printed (pub : PrintedBCL) {s : ℝ} (buffer : s<2486/10000) :
    DensityCut (Set.Iio s) (1/25) := by
  obtain ⟨n0,h⟩:=pub
  obtain ⟨k,hk⟩:=exists_nat_gt ((2486/10000:ℝ)/(2486/10000-s)+1)
  refine ⟨max (max n0 2) k,?_⟩
  intro V _ _ A tf nr inside
  have nA : n0≤Fintype.card V := (le_max_left _ _).trans ((le_max_left _ _).trans nr)
  have nB : 2≤Fintype.card V := (le_max_right _ _).trans ((le_max_left _ _).trans nr)
  have nK : k≤Fintype.card V := (le_max_right _ _).trans nr
  have npos : (0:ℝ)<Fintype.card V := by exact_mod_cast (show 0<Fintype.card V by omega)
  have step : (2486/10000:ℝ)/(2486/10000-s)<Fintype.card V := by
    have le : (k:ℝ)≤Fintype.card V := by exact_mod_cast nK
    linarith only [hk,le]
  have span:=(div_lt_iff₀ (sub_pos.mpr buffer)).mp step
  have hold := mul_le_mul_of_nonneg_right span.le npos.le
  change 2*cost A (fun _=>1)/(Fintype.card V:ℝ)^2<s at inside
  have bill := (div_lt_iff₀ (sq_pos_of_pos npos)).mp inside
  apply h V A tf nA (Or.inl ?_)
  nlinarith only [bill,hold]

theorem low_open_from_printed (pub : PrintedBCL) (A : M I) (tf : TF A) (w : V I)
    (hw : capacities w) (inside : 2*energy A w<2486/10000) : w∈lowCutSet A (1/25) := by
  let s:ℝ:=(2*energy A w+2486/10000)/2
  have lower : 2*energy A w<s := by dsimp [s];linarith
  have upper : s<2486/10000 := by dsimp [s];linarith
  have split:=real_density_cut A tf _ isOpen_Iio (smaller_low_from_printed pub upper) w hw lower
  obtain ⟨S,_,cheap,_⟩:=minimum_from_split A tf hw split
  exact ⟨S,cheap⟩

/-- Continuity at the lower endpoint uses the actual physical graph and a low-degree atom. -/
theorem low_closed_from_printed (pub : PrintedBCL) (A : M I) (tf : TF A) (w : V I)
    (hw : capacities w) (density : 2*energy A w≤2486/10000) : w∈lowCutSet A (1/25) := by
  rcases density.lt_or_eq with lower|equal
  · exact low_open_from_printed pub A tf w hw lower
  let r : ℝ:=2486/10000
  have positive : 0<r := by norm_num [r]
  have same : 2*energy A w=r := equal
  obtain ⟨v,hv⟩ := (density_directions A tf w hw (by rw [same];exact positive)).1
  have prob : capacities (atom v) := ⟨fun i=>by by_cases h : i=v <;> simp [atom,h],by simp [atom]⟩
  have cont : Continuous (capacityPath w (atom v)) := by unfold capacityPath;fun_prop
  have sub : Set.Ioo (0:ℝ) 1 ⊆ (capacityPath w (atom v)) ⁻¹' lowCutSet A (1/25) := by
    intro t ht
    have t0:=ht.1
    have t1:=ht.2
    apply low_open_from_printed pub A tf _ (path_prob hw prob t0.le t1.le)
    have span := R4Rounding.splitCost A tf.symmetry w (atom v) (1-t) t
    change energy A (capacityPath w (atom v) t)=_ at span
    have az : R4Rounding.cost A (atom v)=0 := atom_cost A v (tf.diagonal v)
    rw [az,mul_zero,add_zero,form_symm tf.symmetry w _,atom_row] at span
    have cost := mul_le_mul_of_nonneg_left (hv.trans_eq same) (mul_nonneg (by linarith : 0≤1-t) t0.le)
    change 2*energy A (capacityPath w (atom v) t)<r
    rw [span]
    change 2*((1-t)^2*energy A w+(1-t)*t*row A w v)<r
    rw [show energy A w=r/2 by rw [←same];ring]
    calc
      _ ≤ 2*((1-t)^2*(r/2)+(1-t)*t*r) := mul_le_mul_of_nonneg_left (add_le_add_left cost _) (by norm_num)
      _ = r-t^2*r := by ring
      _ < r := sub_lt_self _ (mul_pos (sq_pos_of_pos t0) positive)
  have shut := closure_minimal sub ((closed_low_cut A (1/25)).preimage cont)
  rw [closure_Ioo (by norm_num : (0:ℝ)≠1)] at shut
  have hit:=shut (show (0:ℝ)∈Set.Icc 0 1 by constructor <;> norm_num)
  change capacityPath w (atom v) 0∈lowCutSet A (1/25) at hit
  rwa [show capacityPath w (atom v) 0=w by funext i;simp [capacityPath]] at hit

theorem printed_necessary {E : I→I→Prop} [DecidableRel E] {w : V I}
    (sy : Symmetric E) (ir : Irreflexive E) (tf : PathStructure.TriangleFree E)
    (hw : capacities w) (pub : PrintedBCL) (bad : 3/125 < beta (matrixOf E) w) :
    (2486/10000 < 2*energy (matrixOf E) w ∧ 2*energy (matrixOf E) w < 3197/10000) ∧
    ∀ S, 1/25 < insideCost (matrixOf E) w S := by
  let A:=matrixOf E
  have tr:=Deletion.matrix_triangle E sy ir tf
  have floor (S : Finset I) : 1/25 < insideCost A w S := by
    by_contra! h
    exact bad.not_ge (arbitrary_small_cut sy ir tf hw S h)
  have high:=upper_from_printed pub
  refine ⟨⟨?_,?_⟩,floor⟩
  · by_contra! h
    obtain ⟨S,c⟩:=low_closed_from_printed pub A tr w hw h
    exact (floor S).not_ge c
  · by_contra! h
    rcases h.lt_or_eq with larger|equal
    · have split:=real_density_cut A tr _ isOpen_Ioi high w hw larger
      obtain ⟨S,_,c,_⟩:=minimum_from_split A tr hw split
      exact (floor S).not_ge c
    · obtain ⟨S,c⟩:=endpoint_high A tr _ high w hw (by norm_num) (by norm_num) equal.symm
      exact (floor S).not_ge c
end SparseHalfSuite.Cuts.GlobalDensityBridge
#print axioms SparseHalfSuite.Cuts.GlobalDensityBridge.printed_necessary




