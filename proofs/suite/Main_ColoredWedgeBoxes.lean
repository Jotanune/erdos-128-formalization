import Main_ColoredMeanCubic
import Main_ColoredMeanFloor
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts CubicLaw
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- On one physical cut both supporting lines and the cubic bound use the same
two wedge densities. Box endpoints enter only by scalar interval inclusions. -/
theorem physical_wedge_rows (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (xn : ∀ i,0≤X i)
    (law : capacities ν) {x y T D : ℝ} (xp : 0<x) (yp : 1/2<y)
    (mass : ∑ i,X i=x) (total : x+y=1) (tp : 0<T) (bad : T≤beta A (fun i=>X i+y*ν i))
    (dn : 0≤D) (cap : ∀ i,0<ν i → row A ν i≤D) (bi : DiscreteParts 2 (1/16)) (tri : DiscreteParts 3 (1/36)) :
    let q:=1-1/(2*y)
    let B:=T/y^2
    let s:=(energy A ν-B)/q
    let W i:=row A X i/x
    let L:=average ν W
    let h:=x/y
    let δ:=(T-energy A X)/y^2/q-h*L
    let Y i:=y*ν i
    let ww:=∑ i,Y i*row A X i*row A X i
    let dw:=∑ i,Y i*row A Y i*row A X i
    ∀ q₀ q₁ B₀ s₁ μ₁ c₀ e₀ e₁ k₀ t : ℝ,
      0≤q₀ → q₀≤q → q≤q₁ → 0<B₀ → B₀≤B → s≤s₁ → energy A ν≤μ₁ →
      c₀≤1/(x*y^2) → e₀≤((1-L)*δ-h*L^2)/q → e₁≤h/q/(y*x^2) →
      k₀≤max 0 (min (energy A ν-D*q) (δ/q)) → 0≤t → t<s₁ →
      let slope:=q₀+B₀*s₁/(s₁-t)^2
      let off:=-B₀*t^2/(s₁-t)^2
      slope*(e₀+e₁*ww)+off≤μ₁-c₀*dw ∧
      slope*k₀+off≤μ₁-c₀*dw ∧ e₀+e₁*ww≤163/500*q₁ := by
  intro q B s W L h δ Y ww dw q₀ q₁ B₀ s₁ μ₁ c₀ e₀ e₁ k₀ t q0 qlo qhi b0 blo shi muhi coef lo wei kfloor t0 thi slope off
  let V₂:=average ν (fun i=>(W i)^2)
  let H:=((1-L)*δ+h*(V₂-L^2))/q
  let U:=max 0 H
  let K:=max 0 (min (energy A ν-D*q) (δ/q))
  let J:=average ν (fun i=>row A ν i*(1/2-W i))
  have raw:=physical_convex_budget A tf X ν xn law xp yp mass total tp bad
  have large : U<s ∧ q*U+B*U/(s-U)≤J:=⟨raw.1,raw.2.1⟩
  have small:=convex_floor_budget A tf X ν xn law xp yp mass total tp bad dn cap
  obtain ⟨_,cross,_⟩:=convex_purchase_averages A tf.symmetry X ν (y:=y) xp mass
  change form A ν X/y=h*L at cross
  dsimp only at small
  rw [cross] at small
  change K<s ∧ q*K+B*K/(s-K)≤J at small
  have cub : H≤163/500*q:=cubic_wedge_budget A tf X ν xn law xp yp mass total tp bad bi tri
  have y0 : 0<y:=by linarith
  have norm : (fun i=>Y i/y)=ν:=by funext i;dsimp only [Y];field_simp
  have units:=wedge_units A X Y x y
  dsimp only at units
  rw [norm] at units
  change J=energy A ν-dw/(x*y^2) ∧ V₂=ww/(y*x^2) at units
  have an (i j : I) : 0≤A i j:=by rcases tf.entries i j with v|v <;> simp [v]
  have Xdeg (i : I) : 0≤row A X i:=by apply sum_nonneg;intro j _;exact mul_nonneg (an i j) (xn j)
  have Y0 (i : I) : 0≤Y i:=mul_nonneg y0.le (law.1 i)
  have Ydeg (i : I) : 0≤row A Y i:=by apply sum_nonneg;intro j _;exact mul_nonneg (an i j) (Y0 j)
  have ww0 : 0≤ww:=sum_nonneg (fun i _=>mul_nonneg (mul_nonneg (Y0 i) (Xdeg i)) (Xdeg i))
  have dw0 : 0≤dw:=sum_nonneg (fun i _=>mul_nonneg (mul_nonneg (Y0 i) (Ydeg i)) (Xdeg i))
  have lower : e₀+e₁*ww≤H:=by
    apply (add_le_add lo (mul_le_mul_of_nonneg_right wei ww0)).trans
    dsimp only [H];rw [units.2];apply le_of_eq;ring
  have upper : J≤μ₁-c₀*dw:=by
    rw [units.1,show dw/(x*y^2)=(1/(x*y^2))*dw by ring]
    exact sub_le_sub muhi (mul_le_mul_of_nonneg_right coef dw0)
  have first:=relaxed_tangent q0 qlo b0 blo shi (le_max_left 0 H) large.1 large.2 (lower.trans (le_max_right 0 H)) t0 thi
  have second:=relaxed_tangent q0 qlo b0 blo shi (le_max_left 0 _) small.1 small.2 kfloor t0 thi
  refine ⟨?_,?_,lower.trans (cub.trans (mul_le_mul_of_nonneg_left qhi (by norm_num)))⟩
  · apply le_trans _ upper
    simpa only [slope,off,neg_mul,neg_div,sub_eq_add_neg] using first
  · apply le_trans _ upper
    simpa only [slope,off,neg_mul,neg_div,sub_eq_add_neg] using second
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.physical_wedge_rows
