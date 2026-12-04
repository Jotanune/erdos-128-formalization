import Main_PolicyMachineMode
import Main_PolicyResidualForms
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem coordinate_radius {z q S g : ℝ} (pos : 0<g) (coord : z^2≤q) (bill : g^2*q≤S) :
    |z|≤Real.sqrt S/g := by
  have cmp:=(mul_le_mul_of_nonneg_left coord (sq_nonneg g)).trans bill
  have non : 0≤S := (mul_nonneg (sq_nonneg g) (sq_nonneg z)).trans cmp
  rw [le_div_iff₀ pos]
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) pos.le) (Real.sqrt_nonneg _)).mp
  rw [mul_pow,sq_abs,Real.sq_sqrt non,mul_comm];exact cmp

theorem full_mode_enclosure (boxes : SpectralReplay.Mat) (A : M (Fin boxes.size))
    (sy : symm A) (w D x : V (Fin boxes.size)) (pos : ∀ i,0<w i) (cap : ∀ i,w i≤1)
    (α t S : ℝ) (gap : t<α) (sq : Square boxes boxes.size)
    (entries : ∀ i j : Fin boxes.size,Encloses (SpectralReplay.atM boxes i.val j.val)
       (pencil (fullStiffness A w D) (fullMass w) α i j)) (ok : SpectralReplay.oneNegative boxes=true)
    (bill : let F:=residual (fullMode A w D x) x t;metric w F F≤S) :
    ∃ (v : V (Fin boxes.size)) (ev a : ℝ),form (fullMass w) v v=1 ∧ ev<α ∧
      (∀ i,row (fullStiffness A w D) v i=ev*row (fullMass w) v i) ∧
      ∀ i,|x i-a*v i|≤Real.sqrt S/(α-t) := by
  let B:=fullMass w
  let H:=fullStiffness A w D
  have sym:=full_forms_symmetric A sy w D
  have coercive (u : V (Fin boxes.size)) (i) : (u i)^2≤form B u u := by rw [full_metric];exact metric_coordinate w u pos cap i
  have ps : PSD B := by
    intro u;rw [full_metric];exact sum_nonneg fun i _=>div_nonneg (mul_self_nonneg _) (pos i).le
  obtain ⟨v,ev,unit,low,eig,sep⟩:=machine_mode boxes H B sym.2 sym.1 coercive α sq entries ok
  let F:=residual (fullMode A w D x) x t
  have bound:=residual_to_projection H B sym.1 ps v unit eig sep gap x F (fun y=>full_residual A w D x y t pos)
  let a:=form B x v
  let y (i : Fin boxes.size):=x i-a*v i
  change (α-t)^2*form B y y≤form B F F at bound
  rw [full_metric,full_metric] at bound
  exact ⟨v,ev,a,unit,low,eig,fun i=>coordinate_radius (sub_pos.mpr gap) (metric_coordinate w y pos cap i) (bound.trans bill)⟩

theorem anchored_combine {n : ℕ} (x v : V (Fin n)) (a : ℝ) :
    anchored (fun i=>x i-a*v i)=fun i=>anchored x i-a*anchored v i := by
  funext k;refine Fin.lastCases ?_ (fun i=>?_) k
  · simp only [(anchored_values _).2,sum_sub_distrib,←mul_sum];ring
  · simp only [(anchored_values _).1]

theorem tangent_mode_enclosure (boxes : SpectralReplay.Mat) (A : M (Fin (boxes.size+1)))
    (sy : symm A) (diag : A (Fin.last boxes.size) (Fin.last boxes.size)=0)
    (d : V (Fin (boxes.size+1))) (x : V (Fin boxes.size)) (pos : ∀ i,0<d i) (cap : ∀ i,d i≤1)
    (α t S : ℝ) (gap : t<α) (sq : Square boxes boxes.size)
    (entries : ∀ i j : Fin boxes.size,Encloses (SpectralReplay.atM boxes i.val j.val)
       (pencil (stiffness A) (massPencil d) α i j)) (ok : SpectralReplay.oneNegative boxes=true)
    (bill : let F:=residual (constrained A d (anchored x)) (anchored x) t;metric d F F≤S) :
    ∃ (v : V (Fin boxes.size)) (ev a : ℝ), form (massPencil d) v v=1 ∧ ev<α ∧
      (∀ i,row (stiffness A) v i=ev*row (massPencil d) v i) ∧
      ∀ i,|anchored x i-a*anchored v i|≤Real.sqrt S/(α-t) := by
  let B:=massPencil d
  let H:=stiffness A
  have sym:=anchored_forms_symmetric A sy d
  have field (u : V (Fin boxes.size)) : form B u u=metric d (anchored u) (anchored u) := (coordinates_metric _ _ _).symm
  have ps : PSD B := by
    intro u;rw [field];exact sum_nonneg fun i _=>div_nonneg (mul_self_nonneg _) (pos i).le
  obtain ⟨v,ev,unit,low,eig,sep⟩:=machine_mode boxes H B sym.2 sym.1 (tangent_coercive d pos cap) α sq entries ok
  let F:=residual (constrained A d (anchored x)) (anchored x) t
  let u:=fun j : Fin boxes.size=>F j.castSucc
  obtain ⟨_,charge,price⟩:=tangent_residual A d t diag pos x
  have bound:=residual_to_projection H B sym.1 ps v unit eig sep gap x u price
  let a:=form B x v
  let y (i : Fin boxes.size):=x i-a*v i
  change (α-t)^2*form B y y≤form B u u at bound
  change form B u u=metric d F F at charge;rw [field,charge] at bound
  refine ⟨v,ev,a,unit,low,eig,fun i=>?_⟩
  have point:=metric_coordinate d (anchored y) pos cap i
  have hv : anchored y i=anchored x i-a*anchored v i := congrFun (anchored_combine x v a) i
  rw [hv] at point;exact coordinate_radius (sub_pos.mpr gap) point (bound.trans bill)
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.coordinate_radius
#print axioms SparseHalfSuite.ReplayBounds.full_mode_enclosure
#print axioms SparseHalfSuite.ReplayBounds.anchored_combine
#print axioms SparseHalfSuite.ReplayBounds.tangent_mode_enclosure

