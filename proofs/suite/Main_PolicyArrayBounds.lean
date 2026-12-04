import Main_PolicyEntryBounds
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def outsideZero {n : ℕ} (u : V (Fin n)) (k : ℕ) := if h : k<n then u ⟨k,h⟩ else 0
def VecTruth {n : ℕ} (a : Vec) (u : V (Fin n)) := a.size=n ∧ ∀ i : Fin n,Encloses (SpectralReplay.get a i.val) (u i)

theorem list_range_sum (f : ℕ→ℝ) (n : ℕ) : ((List.range n).map f).sum=∑ i∈range n,f i := by
  induction n with
  | zero=>simp
  | succ n ih=>simp [List.range_succ,ih,sum_range_succ]

theorem finite_sum {n : ℕ} (u : V (Fin n)) : (∑ i∈range n,outsideZero u i)=∑ j,u j := by
  rw [←Fin.sum_univ_eq_sum_range];simp [outsideZero]

theorem read_all (a : Vec) : makeV a.size (SpectralReplay.get a)=a := by
  apply Array.ext
  · simp [makeV]
  · intro j h h';simp [makeV,SpectralReplay.get,h']

theorem vec_sum {n : ℕ} (a : Vec) (u : V (Fin n)) (items : VecTruth a u) : Encloses (sumV a) (∑ j,u j) := by
  have item k (h : k<n) : Encloses (SpectralReplay.get a k) (outsideZero u k) := by simpa [outsideZero,h] using items.2 ⟨k,h⟩
  have same:=read_all a;rw [items.1] at same
  have h:=sum_made n (SpectralReplay.get a) (outsideZero u) item
  rwa [same,list_range_sum,finite_sum] at h

theorem vec_dot {n : ℕ} (a b : Vec) (u v : V (Fin n)) (ha : VecTruth a u) (hb : VecTruth b v) :
    Encloses (dots a b) (∑ j,u j*v j) := by
  unfold dots
  apply vec_sum
  refine ⟨by simp [makeV,ha.1],?_⟩
  intro i
  rw [make_coord _ _ _ (ha.1.symm ▸ i.isLt)]
  exact product (ha.2 i) (hb.2 i)

theorem vec_residual_budget {n : ℕ} (F d : Vec) (v w : V (Fin n)) (hF : VecTruth F v) (hd : VecTruth d w)
    (lo : ∀ i : Fin n,0<(SpectralReplay.get d i.val).lo) :
    metric w v v*scale^2≤(residualBill F d n:ℝ) := by
  have f k (h : k<n) : Encloses (SpectralReplay.get F k) (outsideZero v k) := by simpa [outsideZero,h] using hF.2 ⟨k,h⟩
  have d0 k (h : k<n) : Encloses (SpectralReplay.get d k) (outsideZero w k) := by simpa [outsideZero,h] using hd.2 ⟨k,h⟩
  have bill:=residual_fold F d n _ _ f d0 (fun k h=>lo ⟨k,h⟩)
  rw [←Fin.sum_univ_eq_sum_range] at bill
  simpa only [metric,outsideZero,dif_pos (Fin.isLt _),Fin.eta,pow_two] using bill
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.list_range_sum
#print axioms SparseHalfSuite.ReplayBounds.finite_sum
#print axioms SparseHalfSuite.ReplayBounds.read_all
#print axioms SparseHalfSuite.ReplayBounds.vec_sum
#print axioms SparseHalfSuite.ReplayBounds.vec_dot
#print axioms SparseHalfSuite.ReplayBounds.vec_residual_budget

