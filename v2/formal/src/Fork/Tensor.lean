import Fork.Pairs

/- Dense integer vectors and bilinear products. Every polarization is
symmetric. Outer.coeff stores the sum of the two orders, without a
division by two. -/
namespace L128.Bound23.Price.Fork
open Erdos128 Host
set_option maxHeartbeats 1500000
abbrev Row := Array ℤ
abbrev Table := Array Row
abbrev Vec := ℕ → ℝ
abbrev Grid := ℕ → ℕ → ℤ

def atI (a : Row) (i : ℕ) := a[i]?.getD 0
def atM (a : Table) (i j : ℕ) := atI (a[i]?.getD #[]) j
def pack (n : ℕ) (f : ℕ → ℤ) : Row := Array.ofFn (fun i : Fin n => f i)
def build (m n : ℕ) (f : Grid) : Table := Array.ofFn (fun i : Fin m => pack n (f i))

theorem at_pack {n i : ℕ} (f : ℕ → ℤ) (hi : i<n) : atI (pack n f) i=f i := by
  simp [pack,atI,Array.getElem?_eq_getElem,hi]

theorem at_build {n m i j : ℕ} (f : Grid) (hi : i<m) (hj : j<n) :
    atM (build m n f) i j=f i j := by
  simp [build,atM,Array.getElem?_eq_getElem,hi,at_pack _ hj]

def totalInt (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => totalInt f n + f n

theorem total_cast (f : ℕ → ℤ) (n : ℕ) :
    (totalInt f n:ℝ)=∑ i ∈ Finset.range n,(f i:ℝ) := by
  induction n with
  | zero => simp [totalInt]
  | succ n ih => rw [totalInt,Int.cast_add,ih,Finset.sum_range_succ]

structure Outer where
  w : ℤ
  x : Row
  y : Row

def Outer.coeff (a : Outer) (i j : ℕ) :=
  a.w*(atI a.x i*atI a.y j+atI a.y i*atI a.x j)

def material (as : List Outer) (i j : ℕ) :=
  (as.map fun a => a.coeff i j).sum

noncomputable section

def eval (n : ℕ) (f : Vec) (x : Row) :=
  ∑ i ∈ Finset.range n,f i*(atI x i:ℝ)
def form (n : ℕ) (f : Vec) (Q : Grid) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,f i*f j*(Q i j:ℝ)
def Outer.evalAt (a : Outer) (n : ℕ) (f : Vec) := (a.w:ℝ)*eval n f a.x*eval n f a.y
def price (n : ℕ) (f : Vec) (as : List Outer) :=
  (as.map (fun x => x.evalAt n f)).sum

variable {n : ℕ} {f : Vec} {Q R : Grid}

theorem eval_pack (n : ℕ) (f : Vec) (x : ℕ → ℤ) :
    eval n f (pack n x)=∑ i ∈ Finset.range n,f i*(x i:ℝ) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [at_pack _ (Finset.mem_range.mp hi)]

theorem form_congr (hQ : ∀ i<n, ∀ j<n,Q i j=R i j) :
    form n f Q = form n f R := by
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
    rw [hQ i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)]

theorem form_add (n : ℕ) (f : Vec) (Q R : Grid) :
    form n f (fun i j => Q i j+R i j)=form n f Q+form n f R := by
  simp only [form,Int.cast_add,mul_add,Finset.sum_add_distrib]

theorem form_sub (n : ℕ) (f : Vec) (Q R : Grid) :
    form n f (fun i j => Q i j-R i j)=form n f Q-form n f R := by
  simp only [form,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]

theorem form_scale (n : ℕ) (f : Vec) (c : ℤ) (Q : Grid) :
    form n f (fun i j => c*Q i j)=(c:ℝ)*form n f Q := by
  simp only [form,Int.cast_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem form_outer (n : ℕ) (f : Vec) (x y : Row) :
    form n f (fun i j => atI x i*atI y j)=eval n f x*eval n f y := by
  unfold form eval
  rw [Finset.sum_mul]
  simp only [Int.cast_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem form_coeff (n : ℕ) (f : Vec) (a : Outer) :
    form n f a.coeff=2*a.evalAt n f := by
  unfold Outer.coeff
  rw [form_scale,form_add,form_outer,form_outer,Outer.evalAt]
  ring

theorem form_price (n : ℕ) (f : Vec) (as : List Outer) :
    form n f (material as)=2*price n f as := by
  induction as with
  | nil => simp [form,material,price]
  | cons a t ih =>
    rw [show material (a::t)=(fun i j => a.coeff i j+material t i j) by
      funext i j;simp [material],form_add,ih,form_coeff]
    simp only [price,List.map_cons,List.sum_cons,mul_add]

theorem price_append (n : ℕ) (f : Vec) (xs ys : List Outer) :
    price n f (xs++ys)=price n f xs+price n f ys := by
  simp [price]

theorem price_flat {α : Type} (n : ℕ) (f : Vec) (F : α → List Outer) (xs : List α)
    (h : ∀ x∈xs,0 ≤ price n f (F x)) :
    0 ≤ price n f (xs.flatMap F) := by
  induction xs with
  | nil => simp [price]
  | cons x xs ih =>
    rw [List.flatMap_cons,price_append]
    exact add_nonneg (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.form_price
