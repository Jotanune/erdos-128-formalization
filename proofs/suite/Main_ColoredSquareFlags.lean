import Main_ColoredSquareSamples
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section

abbrev ColourData (n : ℕ):=(Fin n→Bool)×(Fin n→Fin n→Bool)
def inducedColours {m n : ℕ} (a : ColourData n) (v : Fin m→Fin n) : ColourData m :=
  (fun i=>a.1 (v i),fun i j=>a.2 (v i) (v j))

def squareFlag {J : Type} [Fintype J] (k m : ℕ) (g : ColourData (k+m)→J→ℝ) (a : ColourData (k+(m+m))) :=
  squareDraw k m (fun r v=>g (inducedColours a (Fin.append r v))) id

private def tailLabel {I : Type} (k m : ℕ) (u : Fin (k+(m+m))→I) (right : Bool) : Fin (k+m)→I :=
  let p:=splitTuple I k (m+m) u
  let q:=splitTuple I m m p.2
  Fin.append p.1 (if right then q.2 else q.1)

theorem tail_label_comp {I : Type} (k m : ℕ) (u : Fin (k+(m+m))→I) (right : Bool) :
    tailLabel k m u right=u ∘ tailLabel k m id right := by
  funext j
  refine Fin.addCases (fun i=>?_) (fun i=>?_) j <;> cases right <;> simp [tailLabel,splitTuple]

variable {I : Type} [Fintype I] [DecidableEq I]
theorem observed_flag_square (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    {J : Type} [Fintype J] (k m : ℕ) (g : ColourData (k+m)→J→ℝ) :
    0≤average (sample w (k+(m+m))) (fun u=>squareFlag k m g (observation E S u)) := by
  let F (r : Fin k→I) (v : Fin m→I):=g (observation E S (Fin.append r v))
  have same (u : Fin (k+(m+m))→I) (side : Bool) :
      inducedColours (observation E S u) (tailLabel k m id side)=observation E S (tailLabel k m u side) := by
    rw [tail_label_comp k m u side];rfl
  have price (u : Fin (k+(m+m))→I) : squareFlag k m g (observation E S u)=squareDraw k m F u := by
    apply sum_congr rfl;intro j _
    change g (inducedColours (observation E S u) (tailLabel k m id false)) j *
      g (inducedColours (observation E S u) (tailLabel k m id true)) j=
      g (observation E S (tailLabel k m u false)) j*g (observation E S (tailLabel k m u true)) j
    rw [same,same]
  simp_rw [price];exact rooted_flag_square w hw k m F

theorem order_six_squares {K J : Type} [Fintype K] [DecidableEq K] [Fintype J]
    (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (key : (Fin 6→I)→K) (rep : K→ColourSix)
    (model : ∀ u,∃ s,observation E S u=renameSix (rep (key u)) s)
    (a : ColourData 3→J→ℝ) (b : ColourData 4→J→ℝ) (c : ColourData 5→J→ℝ) :
    let price (F : ColourSix→ℝ):=average (typeMass (sample w 6) key) (fun k=>featureMean F (rep k))
    0≤price (squareFlag 0 3 a) ∧ 0≤price (squareFlag 2 2 b) ∧ 0≤price (squareFlag 4 1 c) := by
  dsimp only;simp_rw [feature_transfer E S w key rep model]
  exact ⟨observed_flag_square E S w hw 0 3 a,observed_flag_square E S w hw 2 2 b,
    observed_flag_square E S w hw 4 1 c⟩
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.tail_label_comp
#print axioms SparseHalfSuite.ColoredCuts.observed_flag_square
#print axioms SparseHalfSuite.ColoredCuts.order_six_squares
