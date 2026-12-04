import Main_CycleGram
open Finset R3Spectral
namespace SparseHalfSuite.Cycle
open Regular
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem antipodal_columns {X : M I} (corrX : X∈corr) {i j : I} (cost : X i j= -1) (k : I) :
    X k j= -X k i := by
  let y (a : I) := 1*atom i a+1*atom j a
  have entry (a b : I) : form X (atom a) (atom b)=X a b := by simp [atom_row,row,atom,mul_ite]
  have zero : form X y y=0 := by
    unfold y;rw [form_add_left,form_add_right,form_add_right,entry,entry,entry,entry,corrX.1 j i,
      corrX.2.1 i,corrX.2.1 j,cost];norm_num
  have null := psd_null corrX.1 corrX.2.2 zero k
  simp [row,y,atom,mul_add,mul_ite,sum_add_distrib] at null
  linarith

theorem positive_value (k : ℕ) :
    0<R4Sphere.sphereValue (adjacency (finRotate (2*k+1))) (uniform (Fin (2*k+1))) := by
  let N := 2*k+1
  let I := Fin N
  let p := finRotate N
  let w := uniform I
  obtain ⟨X,hX,opt⟩ := minimum_exists (adjacency p) w
  have price := R4Sphere.valueAtMin _ _ hX opt
  rw [cycle_gram p _ hX.1] at price
  change 0<R4Sphere.sphereValue (adjacency p) w
  rw [price]
  by_contra! h
  have wp (i : I) : 0<w i := by simp [w,uniform,orderR,I,N];positivity
  have positive i : 0≤w i*w (p i)*(1+X i (p i)) :=
    mul_nonneg (mul_nonneg (wp i).le (wp _).le) (by linarith [(corr_entry hX i (p i)).1])
  have zero := le_antisymm h (sum_nonneg (s:=univ) (fun i _=>positive i))
  have neg i : X (0:I) (p i)= -X 0 i := by
    have xi := (sum_eq_zero_iff_of_nonneg (fun j _=>positive j)).mp zero i (mem_univ i)
    have := (mul_eq_zero.mp xi).resolve_left (mul_pos (wp i) (wp _)).ne'
    exact antipodal_columns hX (by linarith) _
  have walk (j : ℕ) (hj : j<N) : X 0 (⟨j,hj⟩:I)=(-1:ℝ)^j := by
    induction j with
    | zero => simpa using hX.2.1 (0:I)
    | succ j ih =>
      have lo : j<2*k := by dsimp [N] at hj;omega
      have step := neg (⟨j,by omega⟩:I)
      have next : p (⟨j,by dsimp [N];omega⟩:I)=⟨j+1,hj⟩ := finRotate_of_lt lo
      rw [next,ih (by omega)] at step;simpa [pow_succ] using step
  have last := neg (Fin.last (2*k))
  have close : p (Fin.last (2*k))=(0:I) := finRotate_last
  have even : X 0 (Fin.last (2*k))=1 := by
    have atEnd := walk (2*k) (by dsimp [N];omega)
    simpa [pow_mul] using atEnd
  rw [close,even,hX.2.1] at last;norm_num at last

end
end SparseHalfSuite.Cycle
#print axioms SparseHalfSuite.Cycle.antipodal_columns
#print axioms SparseHalfSuite.Cycle.positive_value
