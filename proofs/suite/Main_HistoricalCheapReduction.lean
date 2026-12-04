import Main_HistoricalCheapConcentration
import Main_DiscreteCompletion
open Finset R3Spectral
namespace SparseHalfSuite.CheapHistorical
open Cuts Minimum PathStructure DegreeReduction Deletion Completion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Every violating oriented shore gives all six concentration bounds on the original cut. -/
theorem reduced (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) {w : V I} (hw : capacities w) (S : Finset I)
    (small : value w S≤1/2) (paid : insideCost (matrixOf E) w S≤cap) (bad : tau≤beta (matrixOf E) w) :
    let A:=matrixOf E
    let x:=value w S
    let y:=1-x
    let h:=1/2-x
    let X:=shore w S
    let Y:=shore w Sᶜ
    let m:=form A X Y/x
    49/125≤x ∧ x≤2/5 ∧ y/2-1/2500≤m ∧ (∀ b,row A Y b≤y/2+7/25000) ∧
    tau-x*h/2≤energy A X ∧ energy A X≤tau-x*h/2+11/500000 ∧
    cap+x*h/2-tau/x≤1/64000 ∧ 3449/100000≤energy A Y := by
  classical
  let A:=matrixOf E
  let x:=value w S
  let y:=1-x
  let h:=1/2-x
  let X:=shore w S
  let Y:=shore w Sᶜ
  let C:=form A Y X
  let u:=energy A X
  let j:=energy A Y
  let B:=beta A w
  have tr:=matrix_triangle E sy ir tf
  have X0:=shore_nonneg hw S
  have Y0:=shore_nonneg hw Sᶜ
  have nn i j : 0≤A i j := by rcases tr.entries i j with v|v <;> simp [A,v]
  have u0 : 0≤u := div_nonneg (nonnegative_form A nn X X X0 X0) (by norm_num)
  have cut : u+j≤cap := paid
  have mx : (∑ i,X i)=x := by simp [X,x,value,shore]
  have split:=shore_decomposition w S
  have my : (∑ i,Y i)=y := by
    have eq:=congrArg (fun f : V I=>∑ i,f i) split
    change (∑ i,(X i+Y i))=∑ i,w i at eq;rw [sum_add_distrib,hw.2,mx] at eq
    dsimp [y];linarith
  change x≤1/2 at small
  have big : 1/2≤y := by dsimp [y];linarith
  have scaled:=proportional_shore A tr.symmetry hw Sᶜ my big bad
  change 4*tau*y^2≤j at scaled
  have low : 9/25≤x := by
    by_contra! no
    have ys : 16/25≤y := by dsimp [y];linarith
    have p:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤16/25) ys 2
    dsimp [tau,cap] at scaled cut
    linarith only [p,scaled,cut,u0]
  have lottery:=cut_lottery A tr.symmetry hw S mx small
  change B≤((u+j)+2*h*((u+j)+C))/(2*(1+2*h)^2) at lottery
  have hi : x<1/2 := by
    by_contra! ge
    have h0 : h=0 := by dsimp [h];linarith
    rw [h0] at lottery
    norm_num at lottery
    change tau≤B at bad
    dsimp [tau,cap] at bad cut
    linarith only [lottery,bad,cut]
  have hp : 0<h := by dsimp [h];linarith
  have xp : 0<x := by linarith
  by_cases light : C≤x*h
  · exact (light_impossible low hi cut light (bad.trans lottery)).elim
  haveI : Nonempty I := by
    by_contra! no
    haveI : IsEmpty I := ⟨fun i=>no ⟨i⟩⟩
    have z:=hw.2;simp at z
  obtain ⟨v,_,major⟩ := exists_max_image (univ : Finset I) (row A Y) univ_nonempty
  let a:=row A Y v
  have order:=sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (major i (mem_univ _)) (X0 i))
  have cross := form_symm tr.symmetry X Y
  change form A X Y=C at cross
  rw [←sum_mul] at order
  change form A X Y≤(∑ i,X i)*a at order
  rw [cross,mx] at order
  have capA : a≤2/5:=trace_bound E sy ir tf discrete_completion_proved hw Sᶜ
    ((by norm_num : (1/50:ℝ)≤tau).trans bad) v
  have room : h≤a := by apply le_of_mul_le_mul_left (a:=x) _ xp;linarith only [order,lt_of_not_ge light]
  have short : a<1/2 := by linarith
  have buys:=raw_conversion A tr hw X Y X0 Y0 (fun i=>(congrFun split i).symm) v my
    (show y=1/2+h by dsimp [y,h];ring) hp (a:=a) rfl short room
  let G:=y+h+h^2/(1/2-a)
  have Gp : 0<G := add_pos_of_pos_of_nonneg (by linarith : 0<y+h) (div_nonneg (sq_nonneg h) (by linarith))
  have q:=mul_le_mul_of_nonneg_right (show 2*tau≤2*B by change tau≤B at bad;linarith only [bad]) Gp.le
  have pure := q.trans buys.1
  have l:=q.trans buys.2.1
  have yc:=mul_le_mul_of_nonneg_left cut (show 0≤y by linarith)
  have eq : h*x*(C/x)=h*C := by field_simp;ring
  have mixed : 2*tau*G≤y*cap+h*x*(C/x) := by rw [eq];exact l.trans (add_le_add_right yc _)
  have ma : C/x≤a := (div_le_iff₀ xp).mpr (by linarith only [order,mul_comm x a])
  have large : 3/8<x := by
    by_contra! no
    exact middle_impossible low no short ma (by linarith only [u0,cut]) pure mixed
  have restore:=medium_shore E sy ir tf discrete_completion_proved hw S large hi.le
  have sec:0≤1+h/(1/2-a):=add_nonneg (by norm_num) (div_nonneg hp.le (by linarith))
  have second:=(mul_le_mul_of_nonneg_right bad sec).trans buys.2.2
  have rest : tau≤u+x*h/2:=bad.trans restore
  obtain ⟨lo,up,dl,du,uu,ee,jj⟩ := concentration large.le hi short ma cut rest pure mixed second
  dsimp only
  refine ⟨lo,up,?_,fun b=>(major b (mem_univ _)).trans du,?_,uu,ee,jj⟩
  · change y/2-1/2500≤form A X Y/x
    rw [cross];exact dl
  · change tau-x*h/2≤u;linarith only [rest]
end
end SparseHalfSuite.CheapHistorical
#print axioms SparseHalfSuite.CheapHistorical.reduced
