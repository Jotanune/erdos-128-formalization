import Rigidity_ThreeBlocks
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem choose_model (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w) (S : Finset I)
    (initial : I→Fin 5) (compatible : ∀ i∈S,∀ j∈S,A i j=1 → linked (initial i) (initial j))
    (small : (∑ i,shore w Sᶜ i)≤1/150)
    (minimum : ∀ j,29/150≤∑ i,slice initial (shore w S) j i) :
    ∃ c : I→Fin 5,(∀ i∈S,c i=initial i) ∧ energy (added A c) w≤13/70*energy (absent A c) w := by
  classical
  let u := shore w S
  let e := shore w Sᶜ
  let a := slice initial u
  let x (v : I) (j : Fin 5) := row A (a j) v
  let s (j : Fin 5) := ∑ i,a j i
  have a0 j v : 0≤a j v := by simp only [a,slice,u,shore];split_ifs <;> simp [hw.1 v]
  have x0 v j : 0≤x v j := (nonnegative_degree A tf _ (a0 j) v).1
  choose best _ cheap using fun v=>dominant_label (x v) (x0 v)
  let c (v : I) := if v∈S then initial v else best v
  have keep i (inside : i∈S) : c i=initial i := if_pos inside
  refine ⟨c,keep,?_⟩
  have slices : slice c u=a := by
    funext j i;by_cases is : i∈S <;> simp [slice,a,u,shore,c,is]
  let delta i := labelPrice s (c i)-labelPrice (x i) (c i)
  let high i := delta i<29/300
  let v (i : I) := if high i then e i else 0
  let l (i : I) := if high i then 0 else e i
  let H := missingCycle A a
  have Hpaid : energy (absent A c) u=H := (core_holes A tf.symmetry c u).trans (by rw [slices])
  have u0 i : 0≤u i := by simp only [u,shore];split <;> simp [hw.1 i]
  have e0 i : 0≤e i := by simp only [e,shore];split <;> simp [hw.1 i]
  have v0 i : 0≤v i := by simp only [v];split <;> simp [e0 i]
  have l0 i : 0≤l i := by simp only [l];split <;> simp [e0 i]
  have parts i : v i+l i=e i := by by_cases h : high i <;> simp [v,l,h]
  have full i : w i=u i+v i+l i := by
    rw [add_assoc,parts];by_cases inside : i∈S <;> simp [u,e,shore,inside]
  have size := sum_congr (s₁:=univ) rfl (fun i _=>parts i)
  rw [sum_add_distrib] at size
  have rows i := defect_rows A c u i
  simp only [slices] at rows
  have qbound i : holes (x i)≤H := single_holes A tf a a0 i
  have q0 i : 0≤holes (x i) := sum_nonneg fun j _=>mul_nonneg (x0 i j) (x0 i (j+1))
  have H0 : 0≤H := by
    unfold H missingCycle missingPairs
    apply sum_nonneg;intro j _;apply sum_nonneg;intro i _;apply sum_nonneg;intro t _
    rcases tf.entries i t with eq|eq <;> simp [eq,mul_nonneg (a0 j i) (a0 _ t)]
  let t := Real.sqrt (H/5)
  have t2 : 5*t^2=H := by have z := Real.sq_sqrt (show 0≤H/5 by positivity);dsimp [t];linarith
  have paired i (nz : v i≠0) : high i := by by_contra no;simp [v,no] at nz
  apply defect_budget A tf c w u v l full u0 v0 l0 (s:=29/150) (t:=t) (by norm_num) (by rw [size];exact small)
  · intro i j ui uj
    have inside (r : I) (nz : u r≠0) : r∈S := by by_contra no;simp [u,shore,no] at nz
    by_cases ok : linked (c i) (c j)
    · simp [added,ok]
    · have off : A i j≠1 := by
        intro edge;apply ok;rw [keep _ (inside _ ui),keep _ (inside _ uj)]
        exact compatible _ (inside _ ui) _ (inside _ uj) edge
      simp [added,ok,(tf.entries i j).resolve_right off]
  · intro i j vi vj
    by_cases ok : linked (c i) (c j)
    · simp [added,ok]
    · have hi : delta i<(29/150)/2 := by have h := paired i vi;change delta i<29/300 at h;linarith
      have hj : delta j<(29/150)/2 := by have h := paired j vj;change delta j<29/300 at h;linarith
      simp [added,ok,high_nonedge A tf a a0 c minimum i j hi hj ok]
  · rw [Hpaid,t2]
  · intro i vi
    have hv : delta i<(29/150)/2 := by have z := paired i vi;change delta i<29/300 at z;linarith
    have bound := high_trace (fun j=>(nonnegative_degree A tf _ (a0 j) i).2) hv
    have bill := high_bill (x i) (x0 i) (c i) (s:=29/150) (fun j hj=>
      (show (29/150)/2≤s j-(29/150)/2 by linarith only [minimum j]).trans (bound j hj).le)
    rw [(rows i).2,Hpaid]
    change (∑ j,x i j)-labelPrice (x i) (c i)≤_
    linarith only [bill,qbound i]
  · intro i li
    have out : i∉S := by intro inside;by_cases h : high i <;> simp [l,h,e,shore,inside] at li
    rw [(rows i).2,show c i=best i from if_neg out]
    have ch := cheap i
    change (∑ j,x i j)-labelPrice (x i) (best i)≤3*t
    have t0 : 0≤t := Real.sqrt_nonneg _
    by_contra! h
    have strict := mul_pos (sub_pos.mpr h) (show 0<(∑ j,x i j)-labelPrice (x i) (best i)+3*t by linarith)
    nlinarith only [strict,ch,qbound i,t2]
  · intro i li
    have no : ¬high i := by intro yes;simp [l,yes] at li
    rw [(rows i).1]
    change (29/150)/2≤delta i
    change ¬delta i<29/300 at no;linarith
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.choose_model
