import Colours.Symmetry
import Colours.Centre

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

end

/-- Two values, for parameter zero and one. Their interpolation uses
the threshold of the site in the first position of the sample. -/
structure Due where
  low : ℤ
  high : ℤ

instance : Add Due := ⟨fun a b=>⟨a.low+b.low,a.high+b.high⟩⟩
instance : Zero Due := ⟨⟨0,0⟩⟩
def plain (x : ℤ) : Due := ⟨x,x⟩
def Due.mul (z : Due) (n : ℤ) : Due := ⟨n*z.low,n*z.high⟩
abbrev Bill := View → Due
noncomputable section
universe u v
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w θ : V → ℝ} {χ : V → Fin 3}
  {Ω : Type v} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}
open L128.Flags

def Due.pay (a : Due) (t : ℝ) : ℝ := (1-t)*(a.low:ℝ)+t*(a.high:ℝ)

theorem pay_add (a b : Due) (t : ℝ) :
    (a+b).pay t=a.pay t+b.pay t := by
  change Due.pay ⟨a.low+b.low,a.high+b.high⟩ t=_
  unfold Due.pay
  simp only [Int.cast_add]
  ring

theorem pay_plain (a : ℤ) (t : ℝ) : (plain a).pay t=(a:ℝ) := by
  unfold plain Due.pay
  ring

theorem pay_mul (a : Due) (n : ℤ) (t : ℝ) :
    (a.mul n).pay t=(n:ℝ)*a.pay t := by
  unfold Due.mul Due.pay
  simp only [Int.cast_mul]
  ring

structure Setting (G : SimpleGraph V) (w : V → ℝ) (A : V → V → ℝ) (χ : V → Fin 3)
    (θ : V → ℝ) (p : Ω → ℝ) (B : Reader V Ω) : Prop where
  base : Obstruction G w A
  proper : Proper G χ
  profile : Profile A w χ θ
  coin : Coins G A p B

def bill (χ : V → Fin 3) (θ : V → ℝ) (B : Reader V Ω) (q : Bill) (x : Draw V Ω) : ℝ :=
  (q (view χ B x)).pay (θ (x 0).1)
def Earns (w : V → ℝ) (p : Ω → ℝ) (χ : V → Fin 3) (θ : V → ℝ) (B : Reader V Ω)
    (q : Bill) : Prop :=
  0 ≤ lawMean (iid (sample w p) 6) (bill χ θ B q)

theorem Earns.add {f g : Bill} (a : Earns w p χ θ B f) (b : Earns w p χ θ B g) :
    Earns w p χ θ B (fun v=>f v+g v) := by
  unfold Earns bill
  simp only [pay_add,lawMean_add]
  exact add_nonneg a b

theorem Setting.relabel (h : Setting G w A χ θ p B) (s : Names) :
    Setting G w A (fun x=>s (χ x)) θ p B :=
  ⟨h.base,fun i j e=>s.injective.ne (h.proper i j e),h.profile.relabel s,h.coin⟩

theorem Setting.norm (h : Setting G w A χ θ p B) :
    Normalized (sample w p) := sample_normalized h.base.hw h.coin.law

theorem mean_nonnegative {I : Type*} [Fintype I] {m f : I → ℝ}
    (h : Normalized m) (hh : ∀ i, 0≤f i) : 0 ≤ lawMean m f :=
  sum_nonneg fun i _=>mul_nonneg (h.1 i) (hh i)

def six {T : Type*} (a b c d e f : T) : Fin 6 → T :=
  Fin.cons (α:=fun _:Fin 6=>T) a (Fin.cons (α:=fun _:Fin 5=>T) b
    (Fin.cons (α:=fun _:Fin 4=>T) c (Fin.cons (α:=fun _:Fin 3=>T) d
      (Fin.cons (α:=fun _:Fin 2=>T) e (Fin.cons (α:=fun _:Fin 1=>T) f Fin.elim0)))))

theorem draws {T : Type*} [Fintype T] {m : T → ℝ} (hm : Normalized m)
    (F : (Fin 6 → T) → ℝ) :
    lawMean (iid m 6) F =
      lawMean m (fun a=>lawMean m (fun b=>lawMean m (fun c=>lawMean m (fun d=>
        lawMean m (fun e=>lawMean m (fun f=> F (six a b c d e f))))))) := by
  rw [peel (n:=5)]
  simp only [peel (n:=4),peel (n:=3),peel (n:=2),peel (n:=1),peel (n:=0)]
  refine sum_congr rfl fun a _=>congrArg (m a * ·) ?_
  refine sum_congr rfl fun b _=>congrArg (m b * ·) ?_
  refine sum_congr rfl fun c _=>congrArg (m c * ·) ?_
  refine sum_congr rfl fun d _=>congrArg (m d * ·) ?_
  refine sum_congr rfl fun e _=>congrArg (m e * ·) ?_
  refine sum_congr rfl fun f _=>congrArg (m f * ·) ?_
  refine Eq.trans ?_ (lawMean_const (normalized_iid hm 0) _)
  refine sum_congr rfl fun x _=>congrArg (iid m 0 x * ·) ?_
  have eq : x=Fin.elim0 := funext fun i=>Fin.elim0 i
  rw [eq]
  rfl

end
end L128.Colours
#print axioms L128.Colours.pay_plain
#print axioms L128.Colours.Setting.relabel
#print axioms L128.Colours.draws
