import Density.Symmetry
import Density.Draws
import Balance.Gram.Positive

/-! The fresh coin at an edge of the second wing has a shifted address. Reindex its iid law before applying the square identity. -/
namespace L128.Density
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

open L128.Flags
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}


open L128.Balance.Gram (MatrixBlock Booklet catalogue catalogue_valid)

variable {d : Booklet}

def shift (σ : Order) (x : Site V Ω) : Site V Ω := (x.1,fun i=>x.2 (σ i))

def shiftIso (σ : Order) : Equiv.Perm (Site V Ω) :=
  ⟨shift σ,shift σ.symm,by intro u; simp [shift],by intro u; simp [shift]⟩

omit [Fintype V] [Fintype Ω] in
theorem shift_mass (σ : Order) (x : Site V Ω) :
    sample w p (shift σ x)=sample w p x := by
  exact congrArg (w x.1*·) (Equiv.prod_comp σ (fun i=>p (x.2 i)))

theorem shift_mean (σ : Order) (w : V → ℝ) (p : Ω → ℝ) (f : Site V Ω → ℝ) :
    lawMean (sample w p) (fun u=>f (shift σ u)) = lawMean (sample w p) f := by
  apply Fintype.sum_equiv (shiftIso σ)
  intro x
  exact congrArg (·*f (shift σ x)) (shift_mass σ x).symm

theorem shift_pair (σ : Order) (w : V → ℝ) (p : Ω → ℝ) (f : Site V Ω → Site V Ω → ℝ) :
    lawMean (sample w p) (fun x=>lawMean (sample w p)
      (fun y=>f (shift σ x) (shift σ y))) =
    lawMean (sample w p) (fun x=>lawMean (sample w p) (f x)) := by
  simp only [shift_mean]
  exact shift_mean σ w p (fun x=>lawMean (sample w p) (f x))

theorem shift_triple (σ : Order) (w : V → ℝ) (p : Ω → ℝ)
    (f : Site V Ω → Site V Ω → Site V Ω → ℝ) :
    lawMean (sample w p) (fun x=>lawMean (sample w p) (fun y=>lawMean (sample w p)
      (fun z=>f (shift σ x) (shift σ y) (shift σ z)))) =
    lawMean (sample w p) (fun x=>lawMean (sample w p)
      (fun y=>lawMean (sample w p) (f x y))) := by
  simp only [shift_pair]
  exact shift_mean σ w p (fun x=>lawMean (sample w p) (fun y=>lawMean (sample w p) (f x y)))

theorem shift_quad (σ : Order) (w : V → ℝ) (p : Ω → ℝ)
    (f : Site V Ω → Site V Ω → Site V Ω → Site V Ω → ℝ) :
    lawMean (sample w p) (fun u=>lawMean (sample w p)
      (fun x=>lawMean (sample w p) (fun y=>lawMean (sample w p)
      (fun z=>f (shift σ u) (shift σ x) (shift σ y) (shift σ z))))) =
    lawMean (sample w p) (fun u=>lawMean (sample w p) (fun x=>lawMean (sample w p)
      (fun y=>lawMean (sample w p) (f u x y)))) := by
  simp only [shift_triple]
  exact shift_mean σ w p (fun u=>lawMean (sample w p)
    (fun x=>lawMean (sample w p) (fun y=>lawMean (sample w p) (f u x y))))

theorem square_one {I : Type*} [Fintype I] (hd : d.Valid)
    (k : ℕ) (m : I → ℝ) (f : I → ℕ) :
    0 ≤ lawMean m (fun x=>lawMean m (fun y=>(d.word k (f x) (f y):ℝ))) :=
  hd.positive k m f

theorem product_unpack {I J : Type*} [Fintype I] [Fintype J] (p:I→ℝ) (q:J→ℝ)
    (F:I×J→ℝ) :
    lawMean (productLaw p q) F=lawMean p (fun x=>lawMean q (fun y=>F (x,y))) :=
  fubini p q (fun x y=>F (x,y))

theorem square_pair (hd : d.Valid) (k : ℕ) (σ : Order) (w : V → ℝ) (p : Ω → ℝ)
    (f : Site V Ω → Site V Ω → ℕ) :
    0 ≤ lawMean (sample w p) (fun a=>lawMean (sample w p) (fun b=>
      lawMean (sample w p) (fun c=>lawMean (sample w p) (fun e=>
      (d.word k (f a b) (f (shift σ c) (shift σ e)):ℝ))))) := by
  simp_rw [fun a b=>shift_pair σ w p (fun x y=>(d.word k (f a b) (f x y):ℝ))]
  have H := square_one hd k (productLaw (sample w p) (sample w p))
    (fun x=>f x.1 x.2)
  simpa only [product_unpack] using H

theorem square_triple (hd : d.Valid) (k : ℕ) (σ : Order) (w : V → ℝ) (p : Ω → ℝ)
    (f : Site V Ω → Site V Ω → Site V Ω → ℕ) :
    0 ≤ lawMean (sample w p) (fun a=>lawMean (sample w p) (fun b=>
      lawMean (sample w p) (fun c=>lawMean (sample w p) (fun e=>
      lawMean (sample w p) (fun g=>lawMean (sample w p) (fun i=>
      (d.word k (f a b c) (f (shift σ e) (shift σ g) (shift σ i)):ℝ))))))) := by
  simp_rw [fun a b c=>shift_triple σ w p (fun x y z=>(d.word k (f a b c) (f x y z):ℝ))]
  have H := square_one hd k (productLaw (sample w p)
    (productLaw (sample w p) (sample w p))) (fun x=>f x.1 x.2.1 x.2.2)
  simpa only [product_unpack] using H

theorem square_quad (hd : d.Valid) (k : ℕ) (σ : Order) (w : V → ℝ) (p : Ω → ℝ)
    (f : Site V Ω → Site V Ω → Site V Ω → Site V Ω → ℕ) :
    0 ≤ lawMean (sample w p) (fun a=>lawMean (sample w p) (fun b=>
      lawMean (sample w p) (fun c=>lawMean (sample w p) (fun e=>
      lawMean (sample w p) (fun g=>lawMean (sample w p) (fun i=>
      lawMean (sample w p) (fun j=>lawMean (sample w p) (fun l=>
      (d.word k (f a b c e) (f (shift σ g) (shift σ i) (shift σ j) (shift σ l)):ℝ))))))))) := by
  simp_rw [fun a b c e=>shift_quad σ w p (fun x y z u=>(d.word k (f a b c e) (f x y z u):ℝ))]
  have H := square_one hd k (productLaw (sample w p) (productLaw (sample w p)
    (productLaw (sample w p) (sample w p)))) (fun x=>f x.1 x.2.1 x.2.2.1 x.2.2.2)
  simpa only [product_unpack] using H

end
end L128.Density
#print axioms L128.Density.square_pair
#print axioms L128.Density.square_triple
#print axioms L128.Density.square_quad
