import Main_CenteredCensusPhysical
open Finset R3Spectral
namespace SparseHalfSuite.CenteredCensus
open ReplayBounds
noncomputable section

theorem physical_price (c : Witness) (checked : IntegerChecks c) :
    2*(c.denominator:ℝ)*(c.graph.units.toList.sum:ℝ)^2*
      gramCost (fullAdj c.graph) (Census.weight c.graph) (trial c)=(doubledPay c:ℝ) := by
  obtain ⟨good,_,den,_,_,_,_,_,_,_⟩:=checked
  let d : ℝ:=c.denominator
  let N : ℝ:=c.graph.units.toList.sum
  let A:=fullAdj c.graph
  let w:=Census.weight c.graph
  let X:=trial c
  have dn:d≠0:=by dsimp [d];exact_mod_cast den.ne'
  have nz:N≠0:=by dsimp [N];exact_mod_cast (valid_full_graph c.graph good).1
  have wt (i) : w i=(integerWeight c i:ℝ)/N:=by simp [w,Census.weight,vertexWeight,N,integerWeight]
  have pay : 2*gramCost A w X=∑ i,∑ j,A i j*w i*w j*(1+X i j) := by
    unfold gramCost form row dotCost
    rw [mul_div_cancel₀ _ (by norm_num: (2:ℝ)≠0)]
    simp_rw [Finset.mul_sum]
    rw [←sum_add_distrib];apply sum_congr rfl;intro i _
    rw [←sum_add_distrib];apply sum_congr rfl;intro j _;ring
  change 2*d*N^2*gramCost A w X=_
  rw [show 2*d*N^2*gramCost A w X=d*N^2*(2*gramCost A w X) by ring,pay]
  simp only [doubledPay,Finset.mul_sum,Int.cast_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases e:c.graph.adj i j=true
  · simp only [A,fullAdj,e,if_true,one_mul,wt,X,trial,Int.cast_mul,Int.cast_add]
    change d*N^2*((integerWeight c i:ℝ)/N*((integerWeight c j:ℝ)/N)*(1+(integerGram c i j:ℝ)/d))=_
    field_simp;ring
  · simp [A,fullAdj,e]

theorem physical_degree_band (c : Witness) (checked : IntegerChecks c) (i : Sites c) :
    2/25≤row (fullAdj c.graph) (Census.weight c.graph) i ∧
    row (fullAdj c.graph) (Census.weight c.graph) i≤919/2500 := by
  obtain ⟨good,_,_,_,_,_,_,_,degree,_⟩:=checked
  let N : ℝ:=c.graph.units.toList.sum
  have pos : 0<N:=by dsimp [N];exact_mod_cast Nat.pos_of_ne_zero (valid_full_graph c.graph good).1
  have eq : row (fullAdj c.graph) (Census.weight c.graph) i=(degreeUnits c i:ℝ)/N:=by
    simp only [row,degreeUnits,Int.cast_sum,div_eq_mul_inv,Finset.sum_mul];apply sum_congr rfl;intro j _
    by_cases edge:c.graph.adj i j=true <;> simp [fullAdj,Census.weight,vertexWeight,integerWeight,edge,N,div_eq_mul_inv]
  have low:2*N≤25*(degreeUnits c i:ℝ):=by
    simpa only [N,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using (Int.cast_le (R:=ℝ)).mpr (degree i).1
  have hi:2500*(degreeUnits c i:ℝ)≤919*N:=by
    simpa only [N,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using (Int.cast_le (R:=ℝ)).mpr (degree i).2
  rw [eq];constructor
  · apply (le_div_iff₀ pos).mpr;linarith
  · apply (div_le_iff₀ pos).mpr;linarith

theorem physical_bound (c : Witness) (checked : IntegerChecks c) :
    centeredValue (fullAdj c.graph) (Census.weight c.graph)<7/100 := by
  have face:=physical_face c checked
  have paid:=physical_price c checked
  obtain ⟨good,_,den,_,_,_,_,_,_,strict⟩:=checked
  have d0:(0:ℝ)<c.denominator:=by exact_mod_cast den
  have n0:(0:ℝ)<c.graph.units.toList.sum:=by exact_mod_cast Nat.pos_of_ne_zero (valid_full_graph c.graph good).1
  have cost : 100*(doubledPay c:ℝ)<14*(c.denominator:ℝ)*(c.graph.units.toList.sum:ℝ)^2:=by
    have e:=Int.cast_lt (R:=ℝ) |>.mpr strict
    simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast] using e
  let M:=gramCost (fullAdj c.graph) (Census.weight c.graph) (trial c)
  have signed:0<((7/100:ℝ)-M)*((c.denominator:ℝ)*(c.graph.units.toList.sum:ℝ)^2):=by
    dsimp [M];rw [←paid] at cost;nlinarith only [cost]
  have below:=pos_of_mul_pos_left signed (mul_pos d0 (sq_pos_of_pos n0)).le
  apply lt_of_le_of_lt (centered_le face)
  dsimp [M] at below;linarith

end
end SparseHalfSuite.CenteredCensus
#print axioms SparseHalfSuite.CenteredCensus.physical_price
#print axioms SparseHalfSuite.CenteredCensus.physical_degree_band
#print axioms SparseHalfSuite.CenteredCensus.physical_bound
