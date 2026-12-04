import R4_CompactRay
open Finset
namespace R4Polygon
noncomputable section
/-- Two unit directions with resultant of prescribed length along the first axis. -/
theorem angles (a r t : ℝ) (ha : 0≤a) (hr : 0≤r) (ht : 0≤t)
    (h1 : a≤r+t) (h2 : r≤a+t) (h3 : t≤a+r) :
    ∃ x y u v : ℝ,x^2+y^2=1 ∧ u^2+v^2=1 ∧ a*x+r*u=t ∧ a*y+r*v=0 := by
  by_cases z : t=0
  · exact ⟨1,0,-1,0,by norm_num,by norm_num,by linarith,by ring⟩
  by_cases e : a=0
  · exact ⟨1,0,1,0,by norm_num,by norm_num,by linarith,by ring⟩
  by_cases f : r=0
  · exact ⟨1,0,1,0,by norm_num,by norm_num,by linarith,by ring⟩
  let k := (t^2+a^2-r^2)/(2*t)
  have kt : 2*t*k=t^2+a^2-r^2:=by dsimp [k];field_simp
  have tpos : 0<t:=lt_of_le_of_ne ht (Ne.symm z)
  have pa : 0≤(r+t-a)*(r+a-t):=mul_nonneg (by linarith) (by linarith)
  have pb : 0≤(a+t-r)*(a+t+r):=mul_nonneg (by linarith) (by linarith)
  have klo : -a≤k :=by nlinarith only [kt,pb,tpos]
  have khi : k≤a :=by nlinarith only [kt,pa,tpos]
  have ksq : 0≤a^2-k^2:=by nlinarith only [mul_nonneg (show 0≤a+k by linarith) (sub_nonneg.mpr khi)]
  let l:=Real.sqrt (a^2-k^2)
  have ls : l^2=a^2-k^2:=Real.sq_sqrt ksq
  refine ⟨k/a,l/a,(t-k)/r,-l/r,?_,?_,?_,?_⟩
  · field_simp; nlinarith only [ls]
  · field_simp; nlinarith only [ls,kt]
  · field_simp <;> ring
  · field_simp <;> ring

theorem polygon {ι : Type} [DecidableEq ι] (J : Finset ι) (w : ι → ℝ)
    (nonneg : ∀ i,0≤w i) (t : ℝ) (t0 : 0≤t) (top : t≤∑ i∈J,w i)
    (sides : ∀ i∈J,2*w i≤(∑ j∈J,w j)+t) :
    ∃ x y : ι → ℝ,(∀ i∈J,(x i)^2+(y i)^2=1) ∧
      (∑ i∈J,w i*x i)=t ∧ (∑ i∈J,w i*y i)=0 := by
  classical
  induction J using Finset.induction_on generalizing t with
  | empty => exact ⟨fun _=>1,fun _=>0,by simp,by simpa using (le_antisymm t0 (by simpa using top)),by simp⟩
  | @insert i J hi ih =>
    let b:=∑ j∈J,w j
    let a:=w i
    let r:=min b (a+t)
    have b0 : 0≤b:=Finset.sum_nonneg fun j _=>nonneg j
    have a0 : 0≤a:=nonneg i
    rw [Finset.sum_insert hi] at top
    have hi0 := sides i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi] at hi0
    have r0 : 0≤r:=le_min b0 (by linarith)
    have cond (j) (hj:j∈J) : 2*w j≤b+r:=by
      have le : w j≤b:=Finset.single_le_sum (fun k _=>nonneg k) hj
      have two:=sides j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hi] at two
      dsimp only [r];rw [add_min];exact le_min (by linarith) (by dsimp [a,b];linarith)
    obtain ⟨u,v,unit,ux,uy⟩:=ih r r0 (min_le_left _ _) cond
    have h1 : a≤r+t:=by dsimp only [r];rw [min_add];apply le_min <;> dsimp [a,b] at * <;> linarith
    have h3 : t≤a+r:=by dsimp only [r];rw [add_min];apply le_min <;> dsimp [a,b] at * <;> linarith
    obtain ⟨X,Y,U,V,first,second,xx,yy⟩:=angles a r t a0 r0 t0 h1 (min_le_right _ _) h3
    let x := fun j=>if j=i then X else U*u j-V*v j
    let y := fun j=>if j=i then Y else V*u j+U*v j
    have eq (j) (hj:j∈J) : j≠i:=fun h=>hi (h ▸ hj)
    refine ⟨x,y,?_,?_,?_⟩
    · intro j hj;rcases Finset.mem_insert.mp hj with h|h
      · subst j;simpa [x,y] using first
      · simp [x,y,eq j h]
        nlinarith only [congrArg (fun s : ℝ=>s*((u j)^2+(v j)^2)) second,unit j h]
    · rw [Finset.sum_insert hi]
      simp only [x,if_pos rfl]
      have repl : (∑ j∈J,w j*(if j=i then X else U*u j-V*v j))=
          U*(∑ j∈J,w j*u j)-V*(∑ j∈J,w j*v j) := by
        simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl;intro j hj;rw [if_neg (eq j hj)];ring
      rw [repl,ux,uy];dsimp [a] at xx;linarith
    · rw [Finset.sum_insert hi]
      simp only [y,if_pos rfl]
      have repl : (∑ j∈J,w j*(if j=i then Y else V*u j+U*v j))=
          V*(∑ j∈J,w j*u j)+U*(∑ j∈J,w j*v j) := by
        simp only [Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl;intro j hj;rw [if_neg (eq j hj)];ring
      rw [repl,ux,uy];dsimp [a] at yy;linarith
#print axioms polygon
end
end R4Polygon
