import Density.Sample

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

def eight {T : Type*} (a b c d e f g h : T) : Fin 8 → T :=
  Fin.cons (α:=fun _:Fin 8=>T) a (Fin.cons (α:=fun _:Fin 7=>T) b
    (Fin.cons (α:=fun _:Fin 6=>T) c (Fin.cons (α:=fun _:Fin 5=>T) d
      (Fin.cons (α:=fun _:Fin 4=>T) e (Fin.cons (α:=fun _:Fin 3=>T) f
        (Fin.cons (α:=fun _:Fin 2=>T) g (Fin.cons (α:=fun _:Fin 1=>T) h Fin.elim0)))))))

theorem draws {T : Type*} [Fintype T] {m : T → ℝ} (hm : Normalized m)
    (F : (Fin 8 → T) → ℝ) :
    lawMean (iid m 8) F =
      lawMean m (fun a=>lawMean m (fun b=>lawMean m (fun c=>lawMean m (fun d=>
        lawMean m (fun e=>lawMean m (fun f=>
          lawMean m (fun g=>lawMean m (fun h=> F (eight a b c d e f g h))))))))) := by
  rw [peel (n:=7)]
  simp only [peel (n:=6),peel (n:=5),peel (n:=4),peel (n:=3),peel (n:=2),peel (n:=1),peel (n:=0)]
  refine sum_congr rfl fun a _=>congrArg (m a * ·) ?_
  refine sum_congr rfl fun b _=>congrArg (m b * ·) ?_
  refine sum_congr rfl fun c _=>congrArg (m c * ·) ?_
  refine sum_congr rfl fun d _=>congrArg (m d * ·) ?_
  refine sum_congr rfl fun e _=>congrArg (m e * ·) ?_
  refine sum_congr rfl fun f _=>congrArg (m f * ·) ?_
  refine sum_congr rfl fun g _=>congrArg (m g * ·) ?_
  refine sum_congr rfl fun h _=>congrArg (m h * ·) ?_
  refine Eq.trans ?_ (lawMean_const (normalized_iid hm 0) _)
  refine sum_congr rfl fun x _=>congrArg (iid m 0 x * ·) ?_
  have eq : x=Fin.elim0 := funext fun i=>Fin.elim0 i
  rw [eq]
  rfl

end
end L128.Density
#print axioms L128.Density.draws
