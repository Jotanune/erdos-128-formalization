import Rigidity_Scalar
namespace SparseHalfSuite.Pairs
noncomputable section

/-- Occupy the two selected exterior sides fully and buy x,y,z',r from the
four trace cells (free, first-only, second-only, double price). -/
def Bills (u v z h : ℝ) : Prop := ∀ f g k r : ℝ,
  0≤f → f≤z → 0≤g → g≤h → 0≤k → k≤h → 0≤r → r≤z →
  u+v+f+g+k+r=1/2 → 1/50≤u*(g+r)+v*(k+r)

theorem purchase_mass {u v z h : ℝ} (hz : 1/10≤z) (sizes : z+h=1/5)
    (hpos : 0≤h) (independent : u+v+z≤2/5) (bills : Bills u v z h) : u+v≤1/5 := by
  by_contra! over
  let m := u+v
  let R := 1/2-m-z
  have sm : 1/5<m := over
  have rem : 0≤R := by dsimp [R,m];linarith
  obtain ⟨first,second⟩ := pair_purchase hz sizes sm
  by_cases part : R≤2*h
  · have expense := bills z (R/2) (R/2) 0 (by linarith) le_rfl (by linarith) (by linarith)
      (by linarith) (by linarith) (by norm_num) (by linarith) (by dsimp [R,m];ring)
    have cap := first part
    have gap := sq_pos_of_pos (sub_pos.mpr sm)
    dsimp [m] at gap cap
    dsimp [R,m] at expense
    nlinarith
  · have upper : R-2*h≤z := by dsimp [R,m];linarith
    have expense := bills z h h (R-2*h) (by linarith) le_rfl hpos le_rfl hpos le_rfl (by linarith)
      upper (by dsimp [R,m];ring)
    have less := (second (lt_of_not_ge part)).2
    dsimp [R,m] at expense less
    nlinarith

theorem pair_mass_bound {u v u' v' z h : ℝ} (hz : 1/10≤z) (sizes : z+h=1/5) (hpos : 0≤h)
    (ind₁ : u+v+z≤2/5) (ind₂ : u'+v'+z≤2/5)
    (one : Bills u v z h) (other : Bills u' v' z h) :
    (u+u')+(v+v')≤2/5 := by
  linarith [purchase_mass hz sizes hpos ind₁ one,purchase_mass hz sizes hpos ind₂ other]

/-- Both equality patterns are sufficient as well as necessary. With three
unit masses the positive family has total three; in the other case its support is a singleton. -/
theorem equality_pattern {ι : Type} (x : ι→ℝ) (s : ℝ) (s0 : 0≤s) (s2 : s≤2)
    (pos : ∀ i,0<x i) (cap : ∀ i,x i≤2)
    (pair : ∀ i j,i≠j → x i+x j≤2) (sm : Summable x) (total : ∑' i,x i≤3) :
    (∑' i,x i*min s (x i))=2+s ↔
      (s=1 ∧ (∀ i,x i=1) ∧ ∑' i,x i=3) ∨ (s=2 ∧ ∃ j,x j=2 ∧ ∀ i,i=j) := by
  classical
  refine ⟨(scalar x s s0 s2 pos cap pair sm total).2,?_⟩
  rintro (⟨rfl,units,mass⟩|⟨rfl,j,two,only⟩)
  · have eq : (fun i=>x i*min 1 (x i))=x := funext (fun i=>by simp [units i])
    rw [eq,mass];norm_num
  · rw [tsum_eq_single j (fun i ne=>(ne (only i)).elim),two]
    norm_num
end
end SparseHalfSuite.Pairs
#print axioms SparseHalfSuite.Pairs.purchase_mass
#print axioms SparseHalfSuite.Pairs.pair_mass_bound
#print axioms SparseHalfSuite.Pairs.equality_pattern
