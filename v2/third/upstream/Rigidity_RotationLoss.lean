import Rigidity_IdealShore
import Rigidity_ThreeBlocks
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
noncomputable section
variable {I : Type} [Fintype I]

theorem total_rotation (A : M I) (w : V I) (c : I→Fin 5) (r : Fin 5→ℝ) :
    2*(∑ j,energy A (fun v=>w v*occupation r j (c v)))=
    ∑ u,∑ v,w u*w v*A u v*(∑ j,occupation r j (c u)*occupation r j (c v)) := by
  unfold energy R4Rounding.cost form row
  rw [mul_sum]
  have line j : 2*((∑ u,w u*occupation r j (c u)*(∑ v,A u v*(w v*occupation r j (c v))))/2)=
      ∑ u,∑ v,w u*w v*A u v*(occupation r j (c u)*occupation r j (c v)) := by
    rw [show 2*((∑ u,w u*occupation r j (c u)*(∑ v,A u v*(w v*occupation r j (c v))))/2)=(∑ u,w u*occupation r j (c u)*(∑ v,A u v*(w v*occupation r j (c v)))) by ring]
    apply sum_congr rfl;intro u _;rw [mul_sum]
    apply sum_congr rfl;intro v _;ring
  simp_rw [line,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro i _;rw [sum_comm]

theorem energy_pairs (K : M I) (w : V I) : 2*energy K w=∑ u,∑ v,w u*w v*K u v := by
  unfold energy R4Rounding.cost form row;rw [show 2*((∑ u,w u*∑ j,K u j*w j)/2)=(∑ u,w u*∑ j,K u j*w j) by ring]
  apply sum_congr rfl;intro u _;rw [mul_sum];apply sum_congr rfl;intro v _;ring

theorem rotation_loss (A : M I) (tf : R4Sphere.TF A) (w : V I) (w0 : ∀ i,0≤w i)
    (c : I→Fin 5) (r : Fin 5→ℝ) (lo : ∀ j,7/16≤r j) (hi : ∀ j,r j≤17/29) :
    let f j v := w v*occupation r j (c v)
    (∑ j,energy A (f j))≤(∑ j,energy (fun u v=>modelKernel (c u) (c v)) (f j))-
      (7/16)*energy (absent A c) w+(2+(17/29)^2)*energy (added A c) w := by
  let L : M I := fun u v=>modelKernel (c u) (c v)
  let K := absent A c
  let B := added A c
  let p u v := ∑ j,occupation r j (c u)*occupation r j (c v)
  let C : ℝ := 2+(17/29)^2
  have point u v : A u v*p u v≤L u v*p u v-(7/16)*K u v+C*B u v := by
    have boxes := pair_occupations r lo hi (c u) (c v)
    by_cases link : linked (c u) (c v)
    · have h : 7/16≤p u v := boxes.1 link
      rcases tf.entries u v with eq|eq <;> simp [L,K,B,added,absent,modelKernel,link,eq,h]
    · have h : p u v≤C := boxes.2 link
      rcases tf.entries u v with eq|eq <;> simp [L,K,B,added,absent,modelKernel,link,eq,h]
  have entry u v := mul_le_mul_of_nonneg_left (point u v) (mul_nonneg (w0 u) (w0 v))
  have bound := sum_le_sum (s:=univ) (fun u _=>sum_le_sum (s:=univ) (fun v _=>entry u v))
  have E (U : M I) := total_rotation U w c r
  change _≤(∑ j,energy L _)-_*energy K w+_*energy B w
  have transformed u v : w u*w v*(L u v*p u v-7/16*K u v+C*B u v)=
    w u*w v*L u v*p u v-7/16*(w u*w v*K u v)+C*(w u*w v*B u v) := by ring
  simp only [transformed,sum_add_distrib,sum_sub_distrib,←mul_sum,mul_assoc] at bound
  let W (U : M I) := ∑ u,w u*(∑ v,w v*(U u v*p u v))
  let Z (U : M I) := ∑ u,w u*(∑ v,w v*U u v)
  have total (U : M I) : 2*(∑ j,energy U (fun v=>w v*occupation r j (c v)))=W U := by
    simpa only [W,p,mul_assoc,←mul_sum] using E U
  have cost (U : M I) : 2*energy U w=Z U := by simpa only [Z,mul_assoc,←mul_sum] using energy_pairs U w
  change W A≤W L-7/16*Z K+C*Z B at bound
  dsimp only [C] at bound
  linarith only [bound,total A,total L,cost K,cost B]

end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.total_rotation
#print axioms SparseHalfSuite.Deletion.energy_pairs
#print axioms SparseHalfSuite.Deletion.rotation_loss
