import Projection.Tariffs
import Price.Head

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


variable {r : ℕ}

def draw (G : SimpleGraph V) (x : Fin r→V) (v : V) :=
  spell G x (fun _ : Fin 1=>v)

theorem one_column (r : ℕ) (fan inside : Matrix) :
    alphabet r 1 fan inside=col fan 0 r := by
  have he (n : ℕ) : (accumulate n fun j=>if fan j 0 then 2^j else 0)=col fan 0 n := by
    induction n with
    | zero=>rfl
    | succ n ih=>
      rw [accumulate,col,ih]
      cases fan n 0 <;> simp
  simp [alphabet,accumulate,he]

theorem draw_bit (G : SimpleGraph V) (x : Fin r→V) (v : V) (i : Fin r) :
    (draw G x v).testBit i.val=true ↔ G.Adj (x i) v := by
  unfold draw spell
  rw [one_column,col_bit i.isLt]
  simp [touches]

theorem draw_lt (G : SimpleGraph V) (x : Fin r→V) (v : V) : draw G x v<2^r := by
  unfold draw spell
  rw [one_column]
  exact col_bound _ _ _

theorem single_mean [Fintype V] (w : V→ℝ) (f : (Fin 1→V)→ℝ) :
    lawMean (iid w 1) f=lawMean w (fun v=>f (fun _=>v)) := by
  let e : (Fin 1→V)≃V :=
    ⟨fun x=>x 0,fun v _=>v,fun x=>funext fun i=>congrArg x (Subsingleton.elim 0 i),fun _=>rfl⟩
  apply Fintype.sum_equiv e
  intro x
  change iid w 1 x*f x=w (x 0)*f (fun _=>x 0)
  rw [show (fun _ : Fin 1=>x 0)=x from e.left_inv x]
  simp [iid,Fin.prod_univ_succ]

theorem unit_safe [Fintype V] {T : Book} {q : Fee}
    (h : ∀ i (x : Fin r→V),
      0 ≤ lawMean w (fun a=>lawMean w (fun b=>
        q i (draw G x a) (draw G x b) (decide (G.Adj a b))))) :
    Safe r 1 T G w q := by
  intro i x _
  simp only [single_mean,crossing,↓reduceDIte]
  exact h i x

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.one_column
#print axioms L128.Bound23.Price.Projection.draw_bit
#print axioms L128.Bound23.Price.Projection.draw_lt
#print axioms L128.Bound23.Price.Projection.single_mean
#print axioms L128.Bound23.Price.Projection.unit_safe
