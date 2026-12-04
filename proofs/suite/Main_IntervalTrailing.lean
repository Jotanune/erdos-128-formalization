import Main_IntervalRows
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def Square (M : Mat) (n : ℕ) := M.size=n ∧ ∀ i<n,(RowAt M i).size=n
def Tail (M : Mat) (A : ℕ→ℕ→ℝ) (n j : ℕ) :=
  ∀ r,n>r → j≤r → ∀ s,n>s → j≤s → Encloses (atM M r s) (A r s)

def pivotPass (M : Mat) (j : ℕ) := rectPass (upperRow M.size j) (upperRow M.size j)
  (atM M j j) j M[j]! M

theorem suffix_mem {n j k : ℕ} (hj : j<n) : k∈upperRow n j ↔ j<k ∧ k<n := by
  simp only [upperRow,List.mem_range'];constructor
  · rintro ⟨i,hi,e⟩;omega
  · rintro ⟨a,b⟩;exact ⟨k-(j+1),by omega,by omega⟩

theorem trailing_step (M : Mat) (A : ℕ→ℕ→ℝ) {n j : ℕ} (square : Square M n) (valid : j<n)
    (tail : Tail M A n j) (ok : (atM M j j).avoidZero=true) :
    Square (pivotPass M j) n ∧ Tail (pivotPass M j) (lowerUpdate A j) n (j+1) := by
  let cols := upperRow M.size j
  let pivot := atM M j j
  let top := M[j]!
  have mem (i : ℕ) : i∈cols ↔ j < i ∧ i<n := by dsimp only [cols];rw [square.1,suffix_mem valid]
  have span : ∀ i∈cols,i<M.size := fun i h=>square.1 ▸ ((mem i).mp h).2
  have uniq : cols.Nodup := List.nodup_range'
  have rect := rect_pass_frame cols cols M top j pivot uniq span
  have row i (i0 : i<n) := row_pass_exact cols top ((SpectralReplay.get (RowAt M i) j).div pivot) (RowAt M i) uniq
    (fun s h=>(square.2 i i0) ▸ ((mem s).mp h).2)
  have read i : RowAt (pivotPass M j) i=if i∈cols then rowPass cols top ((SpectralReplay.get (RowAt M i) j).div pivot) (RowAt M i) else RowAt M i := rect.2 i
  have topEq : top=RowAt M j := (read_row M j (square.1 ▸ valid)).symm
  refine ⟨⟨rect.1.trans square.1,fun i h=>?_⟩,?_⟩
  · rw [read];split_ifs
    · exact (row i h).1.trans (square.2 i h)
    · exact square.2 i h
  · intro r hr jr s hs js
    change Encloses (SpectralReplay.get (RowAt (pivotPass M j) r) s) _
    rw [read,if_pos ((mem r).mpr ⟨jr,hr⟩),(row r hr).2,if_pos ((mem s).mpr ⟨js,hs⟩),topEq]
    exact schur_entry (tail j valid le_rfl j valid le_rfl) (tail r hr (by omega) j valid le_rfl)
      (tail j valid le_rfl s hs (by omega)) (tail r hr (by omega) s hs (by omega)) ok
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.suffix_mem
#print axioms SparseHalfSuite.ReplayBounds.trailing_step

