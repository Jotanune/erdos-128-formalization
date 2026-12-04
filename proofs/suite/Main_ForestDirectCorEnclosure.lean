import Main_ForestDirectCorTape
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic
def rawEnclosure (b : OuterRecord) (e : Tape) :=
  enclosure (inputBox b) [0,1,2] (compose (coords b) e)

def upper (b : OuterRecord) (e : Tape) (v : ℚ):Bool:=
  e.checkUpper (baseBox b) v || (rawEnclosure b e).any (fun c=>decide (c.hi≤v))

def lower (b : OuterRecord) (e : Tape) (v : ℚ):Bool:=
  floorCheck e (baseBox b) v || (rawEnclosure b e).any (fun c=>decide (v≤c.lo))

structure Physical (b : OuterRecord) (u : Fin 15→ℝ) : Prop where
  plain : BoxContains (baseBox b) u
  raw : ∃ v, BoxContains (inputBox b) v ∧ (fun k=>(coords b k).eval v)=u

theorem Physical.limits (b : OuterRecord) {u : Fin 15→ℝ} (p : Physical b u) (e : Tape) (v : ℚ):
    (upper b e v=true → e.eval u≤(v:ℝ)) ∧ (lower b e v=true → (v:ℝ)≤e.eval u):=by
  obtain ⟨plain,w,point,exactValues⟩:=p
  have prop {c : QInterval} (bound : rawEnclosure b e=some c):c.Contains (e.eval u):=by
    have result:=enclosure_sound (inputBox b) [0,1,2] (compose (coords b) e) point bound
    rw [compose_eval,exactValues] at result
    exact result
  constructor
  · intro test
    simp only [upper,Bool.or_eq_true] at test
    rcases test with h|h
    · exact e.checkUpper_sound _ _ plain _ h
    · cases hv:rawEnclosure b e with
      | none=>simp [hv] at h
      | some c=>
        have cap : c.hi≤v:=by simpa [hv] using h
        exact (prop hv).2.trans (Rat.cast_le.mpr cap)
  · intro test
    simp only [lower,Bool.or_eq_true] at test
    rcases test with h|h
    · exact floorCheck_sound plain h
    · cases hv:rawEnclosure b e with
      | none=>simp [hv] at h
      | some c=>
        have cap : v≤c.lo:=by simpa [hv] using h
        exact (Rat.cast_le.mpr cap).trans (prop hv).1

theorem matching_coordinates (b : OuterRecord) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop)
    {x z i L : ℝ} (fit : InBox (coord4 x z i L) b.box) (right : 3/8≤(b.xl:ℝ))
    (inside : BoxContains (baseBox b) (entries b T x z i L)):Physical b (entries b T x z i L):=by
  have xb : (b.xl:ℝ)≤x:=(fit 0).1
  have level : (3/128:ℝ)≤T:=by
    have bot : (3/128:ℝ)≤(bandBottom:ℝ):=by norm_num [bandBottom,bandTop]
    exact bot.trans (Rat.cast_le.mpr lo)
  exact ⟨inside,DegreeTape.rawPoint T x z i L 0,input_fits b lo hi fit,coords_exact b (right.trans xb) level⟩

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.Physical.limits
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.matching_coordinates
