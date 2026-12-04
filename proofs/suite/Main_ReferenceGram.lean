import Main_ReferenceLaw
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem avg_square (w f : V X) : (average w f)^2=average w (fun a=>average w (fun b=>f a*f b)) := by
  simp_rw [avg_scale]
  change (∑ i,w i*f i)^2=∑ i,w i*(f i*(∑ j,w j*f j))
  simp_rw [←mul_assoc];rw [←sum_mul,pow_two]

def gram (π : V X) (S : X→Y→ℝ) (i j : Y) := average π (fun b=>S b i*S b j)

theorem gram_square_positive (π : V X) (pos : ∀ b,0≤π b) (S : X→Y→ℝ) (q : V Y) :
    0≤average q (fun i=>average q (fun j=>(gram π S i j)^2)) := by
  have one (i j : Y) : (gram π S i j)^2=average π (fun a=>average π (fun b=>(S a i*S b i)*(S a j*S b j))) := by
    rw [gram,avg_square];congr 1;funext a;congr 1;funext b;ring
  have tr (a b : X) : average q (fun i=>average q (fun j=>(S a i*S b i)*(S a j*S b j)))=(average q (fun i=>S a i*S b i))^2 := (avg_square _ _).symm
  have swap2 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (p : V A) (v : V B) (w : V C) (h : A→B→C→ℝ) :
      average p (fun a=>average v (fun b=>average w (h a b)))=
        average v (fun b=>average w (fun c=>average p (fun a=>h a b c))) := by
    rw [avg_swap p v];congr 1;funext b;exact avg_swap _ _ _
  simp_rw [one]
  rw [show (fun i=>average q (fun j=>average π (fun a=>average π (fun b=>(S a i*S b i)*(S a j*S b j)))))=
    (fun i=>average π (fun a=>average π (fun b=>average q (fun j=>(S a i*S b i)*(S a j*S b j))))) by funext i;exact swap2 _ _ _ _]
  rw [swap2];simp_rw [tr]
  apply sum_nonneg;intro a _;apply mul_nonneg (pos _);apply sum_nonneg;intro b _;exact mul_nonneg (pos _) (sq_nonneg _)

/-- Cross-block squared mass uses at most half the Hilbert--Schmidt norm of a Gram kernel.
The weights do not need to be normalized. -/
theorem opposite_block (π : V X) (p0 : ∀ a,0≤π a) (S : X→Y→ℝ) (w : V Y) (side : Y→Bool) :
    2*(∑ i,w i*(∑ j,w j*(if side i≠side j then (gram π S i j)^2 else 0)))≤
      ∑ i,w i*(∑ j,w j*(gram π S i j)^2) := by
  let sign i : ℝ := if side i then 1 else -1
  let q i := w i*sign i
  have credit := gram_square_positive π p0 S q
  have entry (i j : Y) : w i*(w j*(gram π S i j)^2)-2*(w i*(w j*(if side i≠side j then (gram π S i j)^2 else 0)))=q i*(q j*(gram π S i j)^2) := by
    cases hi : side i <;> cases hj : side j <;> simp [hi,hj,q,sign] <;> ring
  change 0≤∑ i,q i*(∑ j,q j*(gram π S i j)^2) at credit
  change 0≤∑ i,q i*(∑ j,q j*(gram π S i j)^2) at credit
  have eq := sum_congr (s₁:=univ) rfl (fun i _=>sum_congr (s₁:=univ) rfl (fun j _=>entry i j))
  simp only [sum_sub_distrib,←mul_sum] at eq
  linarith only [eq,credit]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.avg_square
#print axioms SparseHalfSuite.Cuts.gram_square_positive
#print axioms SparseHalfSuite.Cuts.opposite_block
