import Main_CenteredCensusData
import Main_CenteredCensusPSD
open Finset R3Spectral
namespace SparseHalfSuite.CenteredCensus
open ReplayBounds
noncomputable section

def trial (c : Witness) (i j : Sites c) : ℝ := (integerGram c i j:ℝ)/(c.denominator:ℝ)

theorem physical_face (c : Witness) (checked : IntegerChecks c) :
    trial c ∈ centeredFeasible (Census.weight c.graph) := by
  obtain ⟨good,pivot,den,gs,sy,diag,center,dd,_,_⟩:=checked
  let d : ℝ:=c.denominator
  let s : ℝ:=c.gramScale
  let X : M (Sites c):=fun i j=>(integerGram c i j:ℝ)
  let H : M (Sites c):=fun i k=>(factor c i k:ℝ)
  let S : M (Sites c):=fun i j=>(residual c i j:ℝ)
  let G : M (Sites c):=fun i j=>∑ k,H i k*H j k
  let u : V (Sites c):=fun i=>(integerWeight c i:ℝ)
  let p : Sites c:=⟨c.pivot,pivot⟩
  let N : ℝ:=c.graph.units.toList.sum
  have gp:=valid_full_graph c.graph good
  have d0 : 0<d:=by dsimp [d];exact_mod_cast den
  have s0 : 0<s:=by dsimp [s];exact_mod_cast gs
  have nz:N≠0:=by dsimp [N];exact_mod_cast gp.1
  have up : u p≠0 := by
    have q:=gp.2.1 p
    have h:0 < c.graph.units[p.val]! :=by simpa using q
    dsimp [u,integerWeight];exact_mod_cast h.ne'
  have symX : symm X:=by intro i j;dsimp [X];exact_mod_cast sy i j
  have symS : symm S:=by intro i j;dsimp [S];exact_mod_cast residual_sym c sy i j
  have cX (i) : row X u i=0:=by
    have h:=congrArg (fun t:ℤ=>(t:ℝ)) (center i)
    simpa only [X,u,row,Int.cast_sum,Int.cast_mul,Int.cast_zero] using h
  have dom (i) : (∑ j, |off S i j|)≤S i i :=by
    have h:=Int.cast_le (R:=ℝ) |>.mpr (dd i)
    simpa only [S,off,Int.cast_sum,Int.cast_ite,Int.cast_zero,Int.cast_abs,apply_ite abs,abs_zero] using h
  have sd:=diagonal_psd S symS dom
  have hg : PSD G:=gram_psd H
  have gx (i j : Sites c) : G i j=(factorGram c i j:ℝ):=by simp only [G,H,factorGram,Int.cast_sum,Int.cast_mul]
  have px : PSD X:=by
    apply restore_pivot X u p up symX cX
    intro y yp
    have paid (i j : Sites c) : s*(y i*(X i j*y j))=d*(y i*(G i j*y j))+y i*(S i j*y j) := by
      by_cases a:i=p
      · subst i;simp [yp]
      by_cases b:j=p
      · subst j;simp [yp]
      have aa:i.val≠c.pivot:=by intro e;exact a (Fin.ext e)
      have bb:j.val≠c.pivot:=by intro e;exact b (Fin.ext e)
      have rest:S i j=s*X i j-d*G i j:=by
        rw [gx];simp [S,residual,aa,bb,s,d,X]
      rw [rest];ring
    have eq : s*form X y y=d*form G y y+form S y y:=by
      simp only [form,row,Finset.mul_sum,←Finset.sum_add_distrib]
      exact sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>paid i j))
    exact nonneg_of_mul_nonneg_right (eq ▸ add_nonneg (mul_nonneg d0.le (hg y)) (sd y)) s0
  have xt (i j) : trial c i j=X i j/d:=rfl
  have wt (i) : Census.weight c.graph i=u i/N:=by simp [Census.weight,vertexWeight,u,N,integerWeight]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j;rw [xt,xt,symX]
  · intro i;rw [trial,diag];exact div_self d0.ne'
  · intro y
    have eq : form (trial c) y y=(form X y y)/d :=by
      simp only [form,row,xt,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul];apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _;ring
    rw [eq];exact div_nonneg (px y) d0.le
  · intro i
    have eq : row (trial c) (Census.weight c.graph) i=(row X u i)/(d*N) :=by
      simp only [row,xt,wt,div_eq_mul_inv,Finset.sum_mul];apply sum_congr rfl;intro j _;ring
    rw [eq,cX,zero_div]

end
end SparseHalfSuite.CenteredCensus
#print axioms SparseHalfSuite.CenteredCensus.physical_face
