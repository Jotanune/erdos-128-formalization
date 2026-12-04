import Main_PolicyPriceLedger
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem distinct_sum {K : Type} [DecidableEq K] (l : List K) (f : K→ℝ) (distinct : l.Nodup) :
    (l.map f).sum=∑ k∈l.toFinset,f k := by
  induction l with
  | nil=>simp
  | cons x l ih=>
    obtain ⟨unused,tail⟩:=List.nodup_cons.mp distinct
    simp [ih tail,unused]

theorem upper_sites_sum (n i : ℕ) (f : ℕ→ℝ) :
    ((upperSites n i).map f).sum=∑ j∈range n,if i<j then f j else 0 := by
  have distinct : (upperSites n i).Nodup := List.nodup_range' 1 (by decide)
  rw [distinct_sum (upperSites n i) f distinct,←sum_filter]
  congr 1;ext j
  simp only [upperSites,List.mem_toFinset,mem_filter,mem_range,List.mem_range'_1]
  omega

theorem counted_price (g : Graph) (x : ℕ→ℝ) : upperPrice g x=
    ∑ i : Fin g.units.size,∑ j : Fin g.units.size,if i<j then edgePrice g x i.val j.val else 0 := by
  unfold upperPrice
  rw [list_range_sum,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl;intro i _
  rw [upper_sites_sum,←Fin.sum_univ_eq_sum_range]
  rfl

theorem graph_physical_price (g : Graph) (x : ℕ→ℝ) (H : M (Fin g.units.size))
    (matrix : ∀ i j : Fin g.units.size,H i j=if g.adj i.val j.val then 1 else 0)
    (sy : symm H) (diag : ∀ i,H i i=0) :
    upperPrice g x=SparseHalfSuite.energy H (fun i=>x i.val) := by
  classical
  let f (i j : Fin g.units.size):=H i j*x i.val*x j.val
  have equ (i j : Fin g.units.size) : edgePrice g x i.val j.val=f i j := by
    unfold edgePrice f;rw [matrix];cases g.adj i.val j.val <;> simp
  have sym (i j : Fin g.units.size) : f i j=f j i := by unfold f;rw [sy i j];ring
  have diagonal (i : Fin g.units.size) : f i i=0 := by simp [f,diag]
  let piece (i j : Fin g.units.size):=if i<j then f i j else 0
  have split (i j : Fin g.units.size) : f i j=piece i j+piece j i := by
    rcases lt_trichotomy i j with l|same|r
    · simp [piece,l,not_lt_of_ge l.le]
    · subst j;simp [piece,diagonal]
    · simp [piece,r,not_lt_of_ge r.le,sym i j]
  have total : (∑ i,∑ j,f i j)=2*(∑ i,∑ j,piece i j) := by
    calc
      _ = ∑ i,∑ j,(piece i j+piece j i) := sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>split i j))
      _ = _ := by simp only [sum_add_distrib];rw [Finset.sum_comm (f:=fun i j=>piece j i)];ring
  have physical : SparseHalfSuite.energy H (fun i=>x i.val)=(∑ i,∑ j,f i j)/2 := by
    unfold SparseHalfSuite.energy R4Rounding.cost form row
    congr 1;apply sum_congr rfl;intro i _
    rw [mul_sum];apply sum_congr rfl;intro j _;dsimp [f];ring
  rw [counted_price,physical,total]
  simp only [equ];change (∑ i,∑ j,piece i j)=_;ring
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.distinct_sum
#print axioms SparseHalfSuite.ReplayBounds.upper_sites_sum
#print axioms SparseHalfSuite.ReplayBounds.counted_price
#print axioms SparseHalfSuite.ReplayBounds.graph_physical_price

