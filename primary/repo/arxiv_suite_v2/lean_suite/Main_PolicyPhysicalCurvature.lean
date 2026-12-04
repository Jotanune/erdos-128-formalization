import Main_PolicyPhysicalDegrees
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section
variable {I : Type} [Fintype I]

theorem centred_offset_form (A : M I) (D h : V I) (m L : ℝ) (zero : (∑ i,h i)=0) :
    form (fun i j=>A i j-(D i-m)*(D j-m)/L) h h =
      form A h h-(∑ i,D i*h i)^2/L := by
  let y:=∑ i,D i*h i
  have shift : (∑ i,(D i-m)*h i)=y := by simp only [sub_mul,sum_sub_distrib,←mul_sum,zero,mul_zero,sub_zero,y]
  have line (i : I) : row (fun i j=>A i j-(D i-m)*(D j-m)/L) h i=row A h i-(D i-m)*y/L := by
    unfold row
    have item j : (A i j-(D i-m)*(D j-m)/L)*h j=A i j*h j-((D i-m)/L)*((D j-m)*h j) := by ring
    simp only [item,sum_sub_distrib,←mul_sum,shift];ring
  unfold form;simp only [line]
  have item i : h i*(row A h i-(D i-m)*y/L)=h i*row A h i-(y/L)*((D i-m)*h i) := by ring
  simp only [item,sum_sub_distrib,←mul_sum,shift,y];ring

theorem normalized_discount (g : Graph) (D : Array ℕ) (L : ℕ) (U : Array ℕ) {n : ℕ} (size : U.size=n+1)
    (non : g.units.toList.sum≠0) (h : V (Fin U.size)) (zero : (∑ i,h i)=0) :
    let N:ℝ:=g.units.toList.sum
    let field (i : Fin U.size):=(D[U[i.val]!]!:ℝ)/N
    let radius:=(L:ℝ)/(2*N^2)
    form (correctedReal g D L U) h h=form (activeReal g U) h h-(∑ i,field i*h i)^2/radius := by
  intro N field radius
  let k : Fin U.size:=⟨n,by omega⟩
  have last : k.val=U.size-1 := by change n=U.size-1;omega
  have np : N≠0 := by dsimp [N];exact_mod_cast non
  have scaled (i : Fin U.size) : (degreeOffset D U i.val:ℝ)=(field i-field k)*N := by
    dsimp only [field,degreeOffset];rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,last,←sub_div,div_mul_cancel₀ _ np]
  have H (i j : Fin U.size) : correctedReal g D L U i j=activeReal g U i j-(field i-field k)*(field j-field k)/radius := by
    unfold correctedReal;rw [scaled,scaled]
    by_cases empty : L=0
    · simp [radius,empty]
    · have lp : (L:ℝ)≠0 := by exact_mod_cast empty
      dsimp only [radius];field_simp;ring
  rw [show correctedReal g D L U=(fun i j=>activeReal g U i j-(field i-field k)*(field j-field k)/radius) from funext (fun i=>funext (H i))]
  exact centred_offset_form _ _ _ _ _ zero

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.centred_offset_form
#print axioms SparseHalfSuite.ReplayBounds.normalized_discount
