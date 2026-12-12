import Selection.Main

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


/-- The matching example uses just one edge. -/
def oneEdge : SimpleGraph Bool where
  Adj u v := u ≠ v
  symm := by intro u v h; exact Ne.symm h
  loopless := by intro u; exact fun h=>h rfl

theorem oneEdge_energy (f : Bool → ℝ) :
    energy oneEdge f = f false*f true := by
  simp [energy,oneEdge,Fintype.sum_bool]
  ring

theorem edge_floor (f : Bool → ℝ) (hf : PhysicalPortion (fun _=>1/2) (3/4) f) :
    1/8 ≤ energy oneEdge f := by
  have hm := hf.2
  rw [Fintype.sum_bool] at hm
  rw [oneEdge_energy]
  linarith only [hm,mul_nonneg (sub_nonneg.mpr (hf.1 false).2)
    (sub_nonneg.mpr (hf.1 true).2)]

theorem edge_law : Model oneEdge (fun _=>1/2) (3/4) (3/4) (1/8) := by
  let f (b : Bool) : ℝ := if b then 1/2 else 1/4
  let g (b : Bool) : ℝ := if b then 1/4 else 1/2
  have hf : PhysicalPortion (fun _=>1/2) (3/4) f := by
    constructor
    · intro b
      cases b <;> norm_num [f]
    · norm_num [f,Fintype.sum_bool]
  have hg : PhysicalPortion (fun _=>1/2) (3/4) g := by
    constructor
    · intro b
      cases b <;> norm_num [g]
    · norm_num [g,Fintype.sum_bool]
  apply (mix_two oneEdge (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
    hf hg (d:=3/4) (by intro b;cases b <;> norm_num [f,g])).weaken
  norm_num [oneEdge_energy,f,g]

theorem sharpness :
    ∃ (G : SimpleGraph Bool) (H : Bool → ℝ), TriangleFree G ∧ Normalized H ∧
      (∃ χ : Bool → Bool,∀ u v,G.Adj u v → χ u ≠ χ v) ∧
      ∀ C : ℝ, Model G H (3/4) (3/4) (C*(3/4)^3/1) ↔ 8/27 ≤ C := by
  refine ⟨oneEdge,fun _=>1/2,?_,?_,⟨id,fun _ _ h=>h⟩,?_⟩
  · intro a b c
    cases a <;> cases b <;> cases c <;> simp [oneEdge]
  · norm_num [Normalized,Fintype.sum_bool]
  · intro C
    constructor
    · rintro ⟨I,fi,π,F,hπ,hf,_,he⟩
      have hh := mean_mono hπ.1 (fun i=>edge_floor (F i) (hf i))
      rw [lawMean_const hπ] at hh
      linarith only [hh,he]
    · intro h
      exact edge_law.weaken (by linarith only [h])

end
end L128.Selection
#print axioms L128.Selection.oneEdge_energy
#print axioms L128.Selection.edge_floor
#print axioms L128.Selection.edge_law
#print axioms L128.Selection.sharpness
