import Density.Sample

/-! Swapping the unused coordinate of a second iid row isolates a fresh edge coin from every mask statistic. -/
namespace L128.Density
open Erdos128 Finset L128.Colours L128.Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ}

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}

def replace {Ω : Type*} (i : Rank) (x y : Rank → Ω) : Rank → Ω :=
  fun j=>if j=i then y j else x j

def flipSeed {Ω : Type*} (i : Rank) (x : (Rank → Ω) × (Rank → Ω)) :=
  (replace i x.1 x.2,replace i x.2 x.1)

theorem flip_involutive {T : Type*} (i : Rank) :
    Function.Involutive (flipSeed (Ω:=T) i) := by
  intro x
  apply Prod.ext <;> funext j <;> by_cases he : j=i <;> simp [flipSeed,replace,he]

omit [Fintype Ω] in
theorem flip_mass (i : Rank) (x : (Rank → Ω) × (Rank → Ω)) :
    productLaw (iid p 8) (iid p 8) (flipSeed i x)=productLaw (iid p 8) (iid p 8) x := by
  simp only [productLaw,iid,flipSeed,←prod_mul_distrib]
  refine prod_congr rfl fun j _=>?_
  by_cases he : j=i <;> simp [replace,he,mul_comm]

theorem fresh_coin (hp : Normalized p) (i : Rank) (F : (Rank → Ω) → ℝ) (g : Ω → ℝ)
    (fresh : ∀ x y, F (replace i x y)=F x) :
    lawMean (iid p 8) (fun x=>F x*g (x i))=lawMean (iid p 8) F*lawMean p g := by
  let m := iid p 8
  let n := productLaw m m
  have H : lawMean n (fun x=>F x.1*g (x.1 i))=lawMean n (fun x=>F x.1*g (x.2 i)) := by
    apply Fintype.sum_equiv (flip_involutive (T:=Ω) i).toPerm
    intro x
    change n x*(F x.1*g (x.1 i))=n (flipSeed i x)*(F (replace i x.1 x.2)*g ((replace i x.2 x.1) i))
    rw [show n (flipSeed i x)=n x from flip_mass i x,fresh]
    simp [replace]
  have hs : lawMean m (fun x=>g (x i)) = lawMean p g :=
    single_mean (p:=fun _ : Rank=>p) (fun _=>hp) i g
  rw [←hs,←independent m m F (fun y=>g (y i)),←H,
      fubini m m (fun x _=>F x*g (x i))]
  simp only [m,lawMean_const (normalized_iid hp _)]

structure Mark (V Ω : Type*) where
  tag : Site V Ω → ℕ
  port : Rank
  fresh : ∀ (i : V) a b, tag (i,replace port a b)=tag (i,a)

abbrev Twin (V Ω : Type*) := Site V Ω × Site V Ω

def twice (w : V → ℝ) (p : Ω → ℝ) : Twin V Ω → ℝ := productLaw (sample w p) (sample w p)

theorem Stage.twin (h : Stage G w A p B) : Normalized (twice w p) :=
  product_normalized h.norm h.norm

def edge (B : Reader V Ω) (r : Mark V Ω) (z : Twin V Ω) : Bool :=
  B (z.2.2 r.port) z.1.1 z.2.1

def tilt (w : V → ℝ) (p : Ω → ℝ) (r : Mark V Ω) (X : ℕ → ℝ) (i : V) :=
  w i*lawMean (iid p 8) (fun z=>X (r.tag (i,z)))

theorem tilt_mass (w : V → ℝ) (p : Ω → ℝ) (r : Mark V Ω) (X : ℕ → ℝ) :
    lawMean (sample w p) (fun z=>X (r.tag z))=mass (tilt w p r X) :=
  sample_fubini w p _

theorem tilt_one (w : V → ℝ) (hp : Normalized p) (r : Mark V Ω) :
    tilt w p r (fun _=>1)=w := by
  funext i
  simp only [tilt,lawMean_const (normalized_iid hp _),mul_one]

theorem tilt_range (hw : Normalized w) (hp : Normalized p) (r : Mark V Ω)
    {X : ℕ → ℝ} (h : ∀ i, -1 ≤ X i ∧ X i≤1) (i : V) :
    -w i ≤ tilt w p r X i ∧ tilt w p r X i ≤ w i := by
  have hn := normalized_iid hp 8
  have lo : lawMean (iid p 8) (fun _=>-1) ≤ lawMean (iid p 8) (fun z=>X (r.tag (i,z))) :=
    sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (h _).1 (hn.1 z)
  have hi : lawMean (iid p 8) (fun z=>X (r.tag (i,z))) ≤ lawMean (iid p 8) (fun _=>1) :=
    sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (h _).2 (hn.1 z)
  rw [lawMean_const hn] at lo hi
  constructor
  · simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left lo (hw.1 i)
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hi (hw.1 i)

end
end L128.Density
#print axioms L128.Density.fresh_coin
#print axioms L128.Density.tilt_mass
#print axioms L128.Density.tilt_range
