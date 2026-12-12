import PetersenStability.Blur

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


abbrev Pattern := Fin 3 → Bool

def light (s : Pattern) (a : Angle) : ℝ := if s a.1=a.2 then 1 else 0
def readAt (G : SimpleGraph V) (r : Fin 3 → V) (b : V) : Pattern :=
  fun i=>if G.Adj b (r i) then false else true

def shadow (G : SimpleGraph V) (X : V → ℝ) (τ : V → Pattern) (a : Angle) (z : V) :=
  av X (fun b=>|hit G b z-light (τ b) a|)

omit [Fintype V] in
theorem light_flip (s : Pattern) (a : Angle) : light s (flip a)=1-light s a := by
  obtain ⟨i,g⟩:=a
  cases g <;> cases h : s i <;> norm_num [light,flip,h]

theorem plus_shadow (G : SimpleGraph V) (X : V → ℝ) (hx : 0<x) (r : Fin 3 → V)
    (i : Fin 3) (z : V) :
    shadow G X (readAt G r) (plus i) z = x*dist G X x (plus (r i)) (plus z) := by
  unfold shadow dist
  rw [mul_div_cancel₀ _ hx.ne']
  congr 1
  funext b
  by_cases a : G.Adj b (r i) <;> by_cases k : G.Adj b z <;>
    norm_num [hit,light,readAt,plus,differ,signAt,bit,a,k]

theorem minus_shadow (G : SimpleGraph V) (X : V → ℝ) (hx : 0<x) (r : Fin 3 → V)
    (i : Fin 3) (z : V) :
    shadow G X (readAt G r) (flip (plus i)) z = x*dist G X x (plus (r i)) (flip (plus z)) := by
  unfold shadow dist
  rw [mul_div_cancel₀ _ hx.ne']
  congr 1
  funext b
  by_cases a : G.Adj b (r i) <;> by_cases k : G.Adj b z <;>
    norm_num [hit,light,readAt,plus,flip,differ,signAt,bit,a,k]

namespace Centers

variable (c : Centers G X Y x) (p : Near G w X Y ε x y)


def err (τ : V → Pattern) (a : Angle) := av (c.weight a) (shadow G X τ a)

include p

theorem err_nn (τ : V → Pattern) (a : Angle) : 0≤c.err τ a :=
  av_nn (c.weight_nn p a) (fun _=>av_nn p.d.left (fun _=>abs_nonneg _))

theorem encode : ∃τ : V → Pattern, ∑ a,c.err τ a≤74000*ε := by
  choose r _ h using fun i=>c.representative p (plus i)
  have H := sum_le_sum (s:=univ) (fun i _=>h i)
  rw [←mul_sum,sum_add_distrib,←mul_sum] at H
  have K : (∑ i,c.direct (plus i) (r i))+(∑ i,c.anti (flip (plus i)) (r i))≤183000*ε := by
    linarith only [H,c.blur_total p,p.ep]
  have E (i : Fin 3) : c.err (readAt G r) (plus i)=x*c.direct (plus i) (r i) := by
    rw [err,funext (plus_shadow G X p.xp r i),av_mul]
    rfl
  have F (i : Fin 3) : c.err (readAt G r) (flip (plus i))=x*c.anti (flip (plus i)) (r i) := by
    rw [err,funext (minus_shadow G X p.xp r i),av_mul]
    rfl
  refine ⟨readAt G r,?_⟩
  rw [both]
  simp only [E,F,←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left K p.xp.le,
    mul_le_mul_of_nonneg_right p.bounds.narrow.2.1 p.ep,p.ep]

end Centers


end
end L128.PetersenStability
#print axioms L128.PetersenStability.plus_shadow
#print axioms L128.PetersenStability.minus_shadow
#print axioms L128.PetersenStability.Centers.encode

