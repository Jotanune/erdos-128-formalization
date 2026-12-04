import R4_Polygon
open Finset
namespace R4Bip
noncomputable section
abbrev cap : ℝ := 919/2500
theorem homogeneous (a b : ℝ) (ab : a+b=1) (b0 : 0<b) :
    a*cap*(1-a/b)≤cap^2/2 := by
  have bound : 2*a*(b-a)≤cap*b:=by
    rw [show b=1-a by linarith];dsimp only [cap]
    nlinarith only [sq_nonneg (8*a-(2+919/2500))]
  calc
    _ = cap*(a*(b-a))/b := by field_simp;ring
    _ ≤ _ := (div_le_iff₀ b0).mpr (by
      calc
        _ = cap*(2*a*(b-a))/2 := by ring
        _ ≤ cap*(cap*b)/2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by norm_num)) (by norm_num)
        _ = _ := by ring)
structure Axis {ι : Type} [Fintype ι] (w : ι → ℝ) (a : ℝ) where
  x : ι → ℝ
  y : ι → ℝ
  z : ι → ℝ
  unit : ∀ i,(x i)^2+(y i)^2+(z i)^2=1
  X : (∑ i,w i*x i)=a
  Y : (∑ i,w i*y i)=0
  Z : (∑ i,w i*z i)=0
  price : ∀ J : Finset ι,(∑ i∈J,w i)≤cap → a*(∑ i∈J,w i*(1-x i))≤cap^2/2

theorem light {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (a b : ℝ)
    (w0 : ∀ i,0≤w i) (a0 : 0≤a) (b0 : 0<b) (sm : a≤b) (ab : a+b=1)
    (mass : ∑ i,w i=b) (atoms : ∀ i,2*w i≤b) : Nonempty (Axis w a) := by
  obtain ⟨u,v,unit,ux,uy⟩:=R4Polygon.polygon univ w w0 0 (by norm_num)
    (Finset.sum_nonneg fun i _=>w0 i) (by intro i _;simpa [mass] using atoms i)
  let t:=a/b
  have t0 : 0≤t:=div_nonneg a0 b0.le
  have t1 : t≤1:=(div_le_one b0).mpr sm
  let l:=Real.sqrt (1-t^2)
  have ls : l^2=1-t^2:=Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr t1) (show 0≤1+t by linarith)])
  refine ⟨⟨fun _=>t,fun i=>l*u i,fun i=>l*v i,?_,?_,?_,?_,?_⟩⟩
  · intro i
    nlinarith only [congrArg (fun s : ℝ=>l^2*s) (unit i (mem_univ i)),ls]
  · rw [←Finset.sum_mul,mass];dsimp [t];field_simp
  · simpa only [mul_left_comm _ l,←Finset.mul_sum,ux,mul_zero]
  · simpa only [mul_left_comm _ l,←Finset.mul_sum,uy,mul_zero]
  · intro J small
    rw [←Finset.sum_mul]
    have r := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr t1)
    exact (mul_le_mul_of_nonneg_left r a0).trans (by simpa [mul_assoc,t] using homogeneous a b ab b0)

theorem heavy {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (a b : ℝ) (j : ι)
    (w0 : ∀ i,0≤w i) (a0 : 0<a) (sm : a≤b) (ab : a+b=1)
    (mass : ∑ i,w i=b) (atom : w j≤cap) (big : b<2*w j) : Nonempty (Axis w a) := by
  classical
  let h:=w j
  let r:=b-h
  have b0 : 0<b:=a0.trans_le sm
  have h0 : 0<h:=by dsimp [h];linarith
  have r0 : 0<r:=by dsimp [r,h];dsimp [cap] at atom;linarith
  have joint : h+r=b:=by dsimp [r];ring
  have hb : r≤h:=by dsimp [r,h];linarith
  obtain ⟨U,V,X,Y,unit1,unit2,ex,ey⟩:=R4Polygon.angles h r a h0.le r0.le a0.le
    (by dsimp [r,h,cap] at *;linarith) (by linarith) (by linarith)
  have cosH : 2*a*h*U=a^2+h^2-r^2 := by
    have e1 := congrArg (fun t : ℝ=>t^2) (show r*X=a-h*U by linarith)
    have e2 := congrArg (fun t : ℝ=>t^2) (show r*Y= -(h*V) by linarith)
    nlinarith only [e1,e2,congrArg (fun t : ℝ=>h^2*t) unit1,congrArg (fun t : ℝ=>r^2*t) unit2]
  have cosR : 2*a*r*X=a^2+r^2-h^2 := by
    nlinarith only [cosH,congrArg (fun t : ℝ=>2*a*t) ex]
  have uy : X≤U := by
    have prod : 0≤(h-r)*((h+r)^2-a^2):=mul_nonneg (sub_nonneg.mpr hb) (by nlinarith [sq_nonneg (b-a),mul_nonneg (show 0≤b-a by linarith) (show 0≤b+a by linarith),congrArg (fun t : ℝ=>t^2) joint])
    apply (le_of_mul_le_mul_left (a:=2*a*h*r) (by nlinarith only [prod,congrArg (fun t : ℝ=>r*t) cosH,congrArg (fun t : ℝ=>h*t) cosR]) (by positivity))
  have smallCost : a*r*(1-X)≤cap^2/2:=by
    have hcap : h≤cap:=atom
    have eq : 2*(a*r*(1-X))=h^2-(a-r)^2 := by linarith only [cosR]
    have hh : h^2≤cap^2:=by gcongr
    calc
      _ = (h^2-(a-r)^2)/2 := by linarith only [eq]
      _ ≤ h^2/2 := div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_right hh (by norm_num)
  let choose (H L : ℝ) := fun i=>if i=j then H else L
  have cost (J : Finset ι) (H L : ℝ) :
      (∑ i∈J,w i*choose H L i)=(∑ i∈J,w i)*L+(if j∈J then h*(H-L) else 0) := by
    have term (i) : w i*choose H L i=w i*L+(if i=j then w i*(H-L) else 0) := by
      by_cases e:i=j <;> simp [choose,e] <;> ring
    simp_rw [term];simp [Finset.sum_add_distrib,Finset.sum_mul,h]
  refine ⟨⟨choose U X,choose V Y,fun _=>0,?_,?_,?_,by simp,?_⟩⟩
  · intro i;by_cases e:i=j <;> simp [choose,e,unit1,unit2]
  · rw [cost,mass];simp only [mem_univ,if_true];dsimp [r] at ex;linarith
  · rw [cost,mass];simp only [mem_univ,if_true];dsimp [r] at ey;linarith
  · intro J maxD
    let D:=∑ i∈J,w i
    have rem := cost J (1-U) (1-X)
    have sub (i) : 1-choose U X i=choose (1-U) (1-X) i:=by by_cases e:i=j <;> simp [choose,e]
    simp_rw [sub];rw [rem]
    have x1 : X≤1:=by nlinarith [sq_nonneg Y]
    by_cases mem:j∈J
    · simp only [mem,if_true]
      have db : D≤b:=by dsimp [D];rw [←mass];exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>w0 i)
      have bound : b*(D*(1-X)+h*((1-U)-(1-X)))≤D*(b-a):=by
        have v := mul_nonneg (mul_nonneg h0.le (sub_nonneg.mpr db)) (sub_nonneg.mpr uy)
        have eq : h*U+(b-h)*X=a:=ex
        nlinarith only [v,congrArg (fun t : ℝ=>D*t) eq]
      have p : D*(1-X)+h*((1-U)-(1-X))≤D*(1-a/b):=by
        apply (mul_le_mul_iff_of_pos_left b0).mp
        convert bound using 1
        field_simp
      have pos : 0≤1-a/b:=sub_nonneg.mpr ((div_le_one b0).mpr sm)
      exact (mul_le_mul_of_nonneg_left (p.trans (mul_le_mul_of_nonneg_right maxD pos)) a0.le).trans (by simpa [mul_assoc] using homogeneous a b ab b0)
    · simp only [mem,if_false,add_zero]
      have hD : D≤r:=by
        have le:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert j J)) (fun i _ _=>w0 i)
        rw [Finset.sum_insert mem,mass] at le
        change h+D≤b at le;dsimp [r];linarith
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr x1)) a0.le).trans (by simpa [mul_assoc] using smallCost)
#print axioms light
#print axioms heavy
end
end R4Bip
