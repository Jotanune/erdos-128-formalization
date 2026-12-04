import Main_ColoredFeatureOrbit
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section

def splitTuple (I : Type) (a b : ℕ) : (Fin (a+b)→I) ≃ (Fin a→I)×(Fin b→I) where
  toFun u:=(u ∘ Fin.castAdd b,u ∘ Fin.natAdd a)
  invFun v:=Fin.append v.1 v.2
  left_inv u:=by
    funext j;refine Fin.addCases (fun i=>?_) (fun i=>?_) j <;> simp
  right_inv v:=by ext i <;> simp

theorem split_sample_average {I : Type} [Fintype I] (w : V I) (a b : ℕ) (f : V ((Fin a→I)×(Fin b→I))) :
    average (sample w (a+b)) (f ∘ splitTuple I a b)=
    average (productLaw (sample w a) (sample w b)) f := by
  let e:=splitTuple I a b
  have law (u : Fin (a+b)→I) : sample w (a+b) u=productLaw (sample w a) (sample w b) (e u):=Fin.prod_univ_add _
  change (∑ u,sample w (a+b) u*f (e u))=_
  simp_rw [law]
  exact e.sum_comp (fun p=>productLaw (sample w a) (sample w b) p*f p)

def squareDraw {I J : Type} [Fintype J] (k m : ℕ) (F : (Fin k→I)→(Fin m→I)→J→ℝ) (u : Fin (k+(m+m))→I) :=
  let p:=splitTuple I k (m+m) u
  let q:=splitTuple I m m p.2
  ∑ j,F p.1 q.1 j*F p.1 q.2 j

theorem rooted_flag_square {I J : Type} [Fintype I] [Fintype J] (w : V I) (hw : capacities w) (k m : ℕ)
    (F : (Fin k→I)→(Fin m→I)→J→ℝ) : 0≤average (sample w (k+(m+m))) (squareDraw k m F) := by
  let f (v : (Fin k→I)×(Fin (m+m)→I)):=∑ j,F v.1 (splitTuple I m m v.2).1 j*F v.1 (splitTuple I m m v.2).2 j
  change 0≤average (sample w (k+(m+m))) (f ∘ splitTuple I k (m+m))
  rw [split_sample_average,product_average]
  have sub (r : Fin k→I) : average (sample w (m+m)) (fun v=>f (r,v)) =
      average (productLaw (sample w m) (sample w m)) (fun p=>∑ j,F r p.1 j*F r p.2 j) :=
    split_sample_average w m m (fun p=>∑ j,F r p.1 j*F r p.2 j)
  simp_rw [sub]
  exact conditional_square (sample w k) (sample w m) (sample_law w hw k) F
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.split_sample_average
#print axioms SparseHalfSuite.ColoredCuts.rooted_flag_square
