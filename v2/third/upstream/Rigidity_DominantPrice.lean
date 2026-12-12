import Rigidity_RotationCore
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
noncomputable section

theorem bad_mass_ordered {a p b c q : ℝ} (a0 : 0≤a) (b0 : 0≤b) (bc : b≤c)
    (pb : b≤p) (qc : c≤q) (win : a+c≤p+q) :
    5*(a+b+c)^2≤9*(a*p+p*b+b*c+c*q+q*a) := by
  let B := b+c
  let u := p-b
  let v := q-c
  have B0 : 0≤B := by dsimp [B];linarith
  have u0 : 0≤u := sub_nonneg.mpr pb
  have v0 : 0≤v := sub_nonneg.mpr qc
  have w : a-b≤u+v := by dsimp [u,v];linarith
  have prod := mul_nonneg (sub_nonneg.mpr bc) v0
  have Q : a*B+3*B^2/4+(a+b)*(u+v)≤a*p+p*b+b*c+c*q+q*a := by
    dsimp [B,u,v] at *;nlinarith only [prod,sq_nonneg (b-c)]
  by_cases lo : 2*a≤B
  · have s := mul_nonneg (sub_nonneg.mpr lo) (show 0≤7*B/4+5*a/2 by positivity)
    have t := mul_nonneg (add_nonneg a0 b0) (add_nonneg u0 v0)
    dsimp [B] at *;nlinarith only [s,t,Q]
  · have z := mul_nonneg (show 0≤2*a-B by linarith) (show 0≤2*a+B/2 by positivity)
    have t := mul_le_mul_of_nonneg_left w (add_nonneg a0 b0)
    have sq := mul_nonneg (sub_nonneg.mpr bc) (show 0≤3*b+c by linarith)
    dsimp [B] at *;nlinarith only [z,Q,t,sq]

theorem bad_mass_local {a p b c q : ℝ} (h0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c)
    (pb : b≤p) (qc : c≤q) (h1 : a+c≤p+q) (h2 : a+b≤p+q) :
    5*(a+b+c)^2≤9*(a*p+p*b+b*c+c*q+q*a) := by
  rcases le_total b c with le|le
  · exact bad_mass_ordered h0 b0 le pb qc h1
  · have := bad_mass_ordered (p:=q) (q:=p) h0 c0 le qc pb (by linarith only [h2])
    linarith only [this]

theorem dominant_label (x : Fin 5→ℝ) (x0 : ∀ i,0≤x i) :
    ∃ k : Fin 5,(∀ j,labelPrice x j≤labelPrice x k) ∧
      5*((∑ j,x j)-labelPrice x k)^2≤9*holes x := by
  obtain ⟨k,_,maxi⟩ := exists_max_image (univ : Finset (Fin 5)) (labelPrice x) univ_nonempty
  have h j := maxi j (mem_univ _)
  refine ⟨k,h,?_⟩
  let a := x k
  let p := x (k+1)
  let b := x (k+2)
  let c := x (k+3)
  let q := x (k+4)
  have pay : labelPrice x k=q+p := rfl
  have rt (d : Fin 5) : labelPrice x (k+d)=x (k+(d+4))+x (k+(d+1)) := by simp [labelPrice,add_assoc]
  have win d := h (k+d);simp only [rt,pay] at win
  have A : p+c≤q+p := win 2
  have B : b+q≤q+p := win 3
  have C : a+b≤q+p := by simpa [a] using win 1
  have D : c+a≤q+p := by simpa [a] using win 4
  have control := bad_mass_local (a:=a) (p:=p) (b:=b) (c:=c) (q:=q) (x0 _) (x0 _) (x0 _)
    (by linarith only [B]) (by linarith only [A]) (by linarith only [D]) (by linarith only [C])
  have total := five_cycle_mass x k
  have cost := five_cycle_mass (fun i=>x i*x (i+1)) k
  have next (d : Fin 5) : k+d+1=k+(d+1) := add_assoc _ _ _
  simp only [next] at cost
  change a*p+p*b+b*c+c*q+q*x (k+0)=holes x at cost
  simp only [add_zero] at cost
  change a+p+b+c+q=∑ i,x i at total
  rw [←total,←cost,pay]
  dsimp only [a] at control ⊢
  linarith only [control]

end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.bad_mass_ordered
#print axioms SparseHalfSuite.Deletion.bad_mass_local
#print axioms SparseHalfSuite.Deletion.dominant_label
