import Rigidity_VegaForm
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Border
open Vega
noncomputable section
variable {K : Type} [Fintype K] {A : M K} {zone : K→Fin 3}
variable {u : V K} {P Q : V (Fin 3)}
variable {a b c d x y s m r : ℝ}


def edgeCost (a b c d x y : ℝ) :=
  a*d+b*c+x*(a+b)+y*(c+d)+x*y

def Test (r s a b c d : ℝ) : Prop :=
  (1/10≤r ∧ s<1/15 ∧ 0≤(a-b)*(c-d)) ∨
  (5/48≤r ∧ s≤1/18)

def Selection (a b c d x y m : ℝ) : Prop :=
  ∃ A B C D X Y : ℝ, (0≤A ∧ A≤a) ∧ (0≤B ∧ B≤b) ∧ (0≤C ∧ C≤c) ∧
    (0≤D ∧ D≤d) ∧ (0≤X ∧ X≤x) ∧ (0≤Y ∧ Y≤y) ∧
    A+B+C+D+X+Y=m ∧ edgeCost A B C D X Y<1/50

theorem ordered_price (paired : 0≤(a-b)*(c-d)) (ux : 0≤x) (uy : 0≤y) :
    8*edgeCost a b c d x y ≤ (a+b+c+d+2*(x+y))^2 := by
  dsimp [edgeCost]
  linarith only [sq_nonneg (a+b+2*y-(c+d+2*x)), paired,mul_nonneg ux uy]

theorem general_price (ux : 0≤x) (uy : 0≤y) :
    8*edgeCost a b c d x y ≤ (a+b+c+d+2*(x+y))^2 + (a+d-(b+c))^2 := by
  dsimp [edgeCost]
  linarith only [sq_nonneg (a+y-(d+x)),sq_nonneg (b+y-(c+x)),mul_nonneg ux uy]

theorem full_price (good : Test r s a b c d) (ns : 0≤s)
    (diff : |a+d-(b+c)|≤s) (ux : 0≤x) (uy : 0≤y)
    (bill : a+b+c+d+2*(x+y)=1/3+s) :
    edgeCost a b c d x y < 1/50 := by
  rcases good with ⟨_,small,paired⟩|⟨_,small⟩
  · have h:=ordered_price paired ux uy
    rw [bill] at h
    linarith only [h,mul_pos (show 0<1/15-s by linarith) (show 0<11/15+s by linarith)]
  · have h:=general_price (a:=a) (b:=b) (c:=c) (d:=d) ux uy
    rw [bill] at h
    obtain ⟨lo,hi⟩:=abs_le.mp diff
    have cap : (a+d-(b+c))^2≤s^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
    linarith only [h,cap,mul_nonneg (sub_nonneg.mpr small) (show 0≤7/9+2*s by linarith)]

theorem fractional_price (good : Test r s a b c d) (ns : 0≤s)
    (diff : |a+d-(b+c)|≤s) (quota : a+b+c+d=1/2-r)
    (nm : 0≤a+b+c+d) :
    edgeCost a b c d 0 0 ≤ 1/50 := by
  rcases good with ⟨mass,_,paired⟩|⟨mass,small⟩
  · have h:=ordered_price paired (le_refl 0) (le_refl 0)
    linarith only [h,mul_nonneg (show 0≤2/5-(a+b+c+d) by linarith)
      (show 0≤2/5+(a+b+c+d) by linarith)]
  · have h:=general_price (a:=a) (b:=b) (c:=c) (d:=d) (le_refl 0) (le_refl 0)
    obtain ⟨lo,hi⟩:=abs_le.mp diff
    have cap : (a+d-(b+c))^2≤s^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
    linarith only [h,cap,mul_nonneg (sub_nonneg.mpr small) (show 0≤1/18+s by linarith),
      mul_nonneg (show 0≤19/48-(a+b+c+d) by linarith)
        (show 0≤19/48+(a+b+c+d) by linarith)]

end
end SparseHalfSuite.Graphon.Third.Border
#print axioms SparseHalfSuite.Graphon.Third.Border.ordered_price
#print axioms SparseHalfSuite.Graphon.Third.Border.general_price
#print axioms SparseHalfSuite.Graphon.Third.Border.full_price
#print axioms SparseHalfSuite.Graphon.Third.Border.fractional_price
