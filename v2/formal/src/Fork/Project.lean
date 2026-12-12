import Fork.Moments
import Price.Atlas

/- Evaluate a certified four-root quadratic on every eight-vertex
template. Here the incidence counts are actual permutation counts. -/
namespace L128.Bound23.Price.Fork
open Erdos128 Host Host.Plain Flags Universal Universal.Terminal
set_option maxHeartbeats 1500000

def projectAt (s : Stamp) (Q : Grid) (rs : List ℕ) :=
  (rs.map fun x => (count x:ℤ)*s.value Q (dec (Price.value x))).sum

def output (a : Sheet) (s : Stamp) (Q : Grid) :=
  pack 410 fun i => projectAt s Q (((a i)[s.type]?).getD [])

noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {s : Stamp} {Q : Grid} {a : Sheet} {i : ℕ}

def Physical (G : SimpleGraph V) (w : V → ℝ) (s : Stamp) (Q : Grid) : Prop :=
  ∀ r, s.field.matches G r → 0 ≤ form s.n (s.law G w r) Q

theorem project_cast (s : Stamp) (Q : Grid) (rs : List ℕ) :
    (projectAt s Q rs:ℝ) =
    (rs.map fun x => (count x:ℝ)*(s.value Q (dec (Price.value x)):ℝ)).sum := by
  induction rs with
  | nil => simp [projectAt]
  | cons x xs ih =>
    simp only [projectAt,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,Int.cast_natCast] at *
    rw [ih]

theorem output_cast (ha : Proof 0 410 a) (hs : s.test=true) (hi : i<410) :
    (atI (output a s Q) i:ℝ) = ((contents s.field i).map (fun t => (s.value Q t:ℝ))).sum := by
  obtain ⟨hl,_,hp⟩ := Stamp.setup hs
  rw [output,at_pack _ hi,project_cast,contents,hp]
  have h := ha i (Nat.zero_le i) hi s.type (by omega) (fun t => (s.value Q t:ℝ))
  rw [arity,if_pos hl] at h
  exact h.symm

def earns (tf : TriangleFree G) (w : V → ℝ) (y : Row) :=
  ∑ i ∈ Finset.range book8.size, (plain tf).P w i * (atI y i:ℝ)

theorem project (ha : Proof 0 410 a) (hs : s.test=true)
    (tf : TriangleFree G) (hw : Normalized w) (h : Physical G w s Q) :
    0 ≤ earns tf w (output a s Q) := by
  let F (t : Tile) := (s.value Q t:ℝ)
  have he (i) (hi : i ∈ Finset.range book8.size) :
      (atI (output a s Q) i:ℝ) = ((contents s.field i).map F).sum :=
    output_cast ha hs (Finset.mem_range.mp hi)
  have hpass : pass (edge s.field.edges) s.field.roots=true := (Stamp.setup hs).2.1
  unfold earns
  rw [Finset.sum_congr rfl (fun i hi => congrArg (fun z => (plain tf).P w i*z) (he i hi)),
      transport tf w hpass (Or.inl rfl) F]
  refine mul_nonneg (by norm_num) (conditional_four hw rfl F ?_)
  intro r hr
  rw [show onPairs G w r F = form s.n (s.law G w r) Q from Stamp.quartic hs tf hr w Q]
  exact h r hr

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.project
