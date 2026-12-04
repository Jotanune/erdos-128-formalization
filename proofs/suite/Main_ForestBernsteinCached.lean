import Main_ForestArithmeticParametricBernstein
namespace SparseHalfSuite.ForestArithmetic
variable {n : ℕ}

def fourEnclosures (c : Fin 4→Expr n) (box : Fin n→QInterval) : Option (Fin 4→QInterval) := do
  let a←(c 0).enclose box
  let b←(c 1).enclose box
  let e←(c 2).enclose box
  let f←(c 3).enclose box
  return ![a,b,e,f]
theorem four_enclosures_sound (c : Fin 4→Expr n) (box : Fin n→QInterval) (v : Fin n→ℝ)
    (hv : BoxContains box v) {ranges : Fin 4→QInterval} (ok : fourEnclosures c box=some ranges):
    BoxContains ranges (fun i=>(c i).eval v):=by
  cases h0 : (c 0).enclose box with
  | none=>simp [fourEnclosures,h0] at ok
  | some a=>
    cases h1 : (c 1).enclose box with
    | none=>simp [fourEnclosures,h0,h1] at ok
    | some b=>
      cases h2 : (c 2).enclose box with
      | none=>simp [fourEnclosures,h0,h1,h2] at ok
      | some e=>
        cases h3 : (c 3).enclose box with
        | none=>simp [fourEnclosures,h0,h1,h2,h3] at ok
        | some f=>
          simp [fourEnclosures,h0,h1,h2,h3] at ok
          subst ranges;intro i;fin_cases i
          · exact (c 0).enclose_sound box v hv h0
          · exact (c 1).enclose_sound box v hv h1
          · exact (c 2).enclose_sound box v hv h2
          · exact (c 3).enclose_sound box v hv h3

def cachedBernstein (cubic : Bool) (c : Fin 4→Expr n) (box : Fin n→QInterval) (l u U : ℚ):Bool:=
  match fourEnclosures c box with
  | none=>false
  | some values=>if cubic then checkCubic values l u U else checkQuadratic values l u U

theorem cached_quadratic_sound (c : Fin 4→Expr n) (box : Fin n→QInterval) (v : Fin n→ℝ)
    (hv : BoxContains box v) (l u U : ℚ) (d : ℝ) (hd : (l:ℝ)≤d ∧ d≤(u:ℝ))
    (ok : cachedBernstein false c box l u U=true):
    quadraticValue ((c 0).eval v) ((c 1).eval v) ((c 2).eval v) d≤(U:ℝ):=by
  cases h : fourEnclosures c box with
  | none=>simp [cachedBernstein,h] at ok
  | some ranges=>
    exact checkQuadratic_sound ranges _ (four_enclosures_sound c box v hv h) l u U d hd
      (by simpa [cachedBernstein,h] using ok)

theorem cached_cubic_sound (c : Fin 4→Expr n) (box : Fin n→QInterval) (v : Fin n→ℝ)
    (hv : BoxContains box v) (l u U : ℚ) (d : ℝ) (hd : (l:ℝ)≤d ∧ d≤(u:ℝ))
    (ok : cachedBernstein true c box l u U=true):
    cubicValue ((c 0).eval v) ((c 1).eval v) ((c 2).eval v) ((c 3).eval v) d≤(U:ℝ):=by
  cases h : fourEnclosures c box with
  | none=>simp [cachedBernstein,h] at ok
  | some ranges=>
    exact checkCubic_sound ranges _ (four_enclosures_sound c box v hv h) l u U d hd
      (by simpa [cachedBernstein,h] using ok)
end SparseHalfSuite.ForestArithmetic
#print axioms SparseHalfSuite.ForestArithmetic.four_enclosures_sound
#print axioms SparseHalfSuite.ForestArithmetic.cached_quadratic_sound
#print axioms SparseHalfSuite.ForestArithmetic.cached_cubic_sound
