import Main_SmallCutTangent
import Main_RawCut
import Rigidity_FiveSets
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem cut_lottery (A : M I) (sy : symm A) {w : V I} (hw : capacities w) (S : Finset I)
    {x : ℝ} (mass : ∑ i,shore w S i=x) (small : x≤1/2) :
    let i := insideCost A w S
    let C := form A (shore w Sᶜ) (shore w S)
    beta A w≤(i+2*(1/2-x)*(i+C))/(2*(1+2*(1/2-x))^2) := by
  let X := shore w S
  let Y := shore w Sᶜ
  have split : (fun i=>Y i+X i)=w := by simpa [X,Y,add_comm] using shore_decomposition w S
  have m := congrArg (fun f : V I=>∑ i,f i) split
  simp only [sum_add_distrib,hw.2] at m
  have sx : (∑ i,X i)=x := mass
  have my : (∑ i,Y i)=(1+2*(1/2-x))/2 := by change (∑ i,Y i)+(∑ i,X i)=1 at m;linarith
  have mx : (∑ i,X i)=(1-2*(1/2-x))/2 := by linarith
  have coin := (lottery A sy Y X (2*(1/2-x)) (by linarith) (shore_nonneg hw _) (shore_nonneg hw _) my mx).2.2.2
  rw [split] at coin
  have bill := R4Rounding.splitCost A sy Y X 1 1
  simp only [one_mul,mul_one,one_pow,split] at bill
  change energy A w=energy A Y+energy A X+form A Y X at bill
  change beta A w≤(energy A Y+energy A X+2*(1/2-x)*energy A w)/_ at coin
  dsimp only [insideCost];rw [bill] at coin
  simpa only [X,Y,add_comm (energy A (shore w Sᶜ)) (energy A (shore w S))] using coin

theorem cheap_smaller (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (ext : DiscreteCompletion) {w : V I} (hw : capacities w) (S : Finset I)
    (small : (∑ i,shore w S i)≤1/2) (budget : insideCost (matrixOf E) w S≤3/100) :
    beta (matrixOf E) w≤1/50 := by
  classical
  by_contra! bad
  let A := matrixOf E
  let X := shore w S
  let Y := shore w Sᶜ
  let x := ∑ i,X i
  let y := 1-x
  let h := 1/2-x
  let u := energy A X
  let j := energy A Y
  let C := form A Y X
  let b := beta A w
  have tr := matrix_triangle E sy ir tf
  have x0 := shore_nonneg hw S
  have y0 := shore_nonneg hw Sᶜ
  have nn i j : 0≤A i j := by rcases tr.entries i j with v|v <;> simp [A,v]
  have u0 : 0≤u := div_nonneg (nonnegative_form A nn X X x0 x0) (by norm_num)
  have cut : u+j≤3/100 := budget
  have split := shore_decomposition w S
  have my : (∑ i,Y i)=y := by
    have eq := congrArg (fun f : V I=>∑ i,f i) split
    change (∑ i,(X i+Y i))=∑ i,w i at eq;rw [sum_add_distrib,hw.2] at eq
    dsimp [y,x];linarith
  have big : 1/2≤y := by dsimp [y];change x≤1/2 at small;linarith
  have scaled := proportional_shore A tr.symmetry hw Sᶜ my big (le_refl b)
  have lower : 3/8<x := by
    by_contra! l
    have ys : 5/8≤y := by dsimp [y];linarith
    have base := mul_le_mul_of_nonneg_right (show (1/50:ℝ)≤b from bad.le) (sq_nonneg y)
    change 4*b*y^2≤j at scaled
    nlinarith only [scaled,base,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/8) ys 2,cut,u0]
  have lottery := cut_lottery A tr.symmetry hw S (x:=x) rfl small
  change b≤((u+j)+2*h*((u+j)+C))/(2*(1+2*h)^2) at lottery
  have hi : x<1/2 := by
    by_contra! ge
    have h0 : h=0 := by dsimp [h];change x≤1/2 at small;linarith
    rw [h0] at lottery;norm_num at lottery
    linarith only [lottery,bad,cut]
  have hp : 0<h := by dsimp [h];linarith
  have xp : 0<x := by linarith
  by_cases light : C≤x*h
  · have exclusion := small_mean lower.le hi cut light lottery
    exact (not_lt_of_ge bad.le) exclusion
  haveI : Nonempty I := by
    by_contra! no
    haveI : IsEmpty I := ⟨fun i=>no ⟨i⟩⟩
    have zero := hw.2;simp at zero
  obtain ⟨v,_,major⟩ := exists_max_image (univ : Finset I) (row A Y) univ_nonempty
  let a := row A Y v
  have mx := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (major i (mem_univ _)) (x0 i))
  have cross := form_symm tr.symmetry X Y
  change form A X Y=C at cross
  rw [←sum_mul] at mx;change form A X Y≤x*a at mx;rw [cross] at mx
  have mshort : a≤2/5 := trace_bound E sy ir tf ext hw Sᶜ bad.le v
  have room : h≤a := by apply le_of_mul_le_mul_left (a:=x) _ xp;linarith only [mx,lt_of_not_ge light]
  have buys := raw_conversion A tr hw X Y x0 y0 (fun i=>(congrFun split i).symm) v my
    (show y=1/2+h by dsimp [y,h];ring) hp (a:=a) rfl (by linarith) room
  have restore := medium_shore E sy ir tf ext hw S (by simpa [x,X,shore,value] using lower)
    (by simpa [x,X,shore,value] using hi.le)
  have xm : value w S=x := by simp [value,x,X,shore]
  rw [xm] at restore
  let G := y+h+h^2/(1/2-a)
  have gp : 0<G := add_pos_of_pos_of_nonneg (by linarith : 0<y+h) (div_nonneg (sq_nonneg h) (by linarith))
  have qu := mul_lt_mul_of_pos_right (show 2*(1/50:ℝ)<2*b by linarith only [bad]) gp
  have left := qu.trans_le buys.1
  have right := qu.trans_le buys.2.1
  have yc := mul_le_mul_of_nonneg_left cut (show 0≤y by linarith)
  have eq : h*x*(C/x)=h*C := by field_simp;ring
  apply small_cut_obstruction (a:=a) (m:=C/x) (j:=j) (u:=u) lower hi (by linarith) ((div_le_iff₀ xp).mpr (by linarith only [mx])) cut u0
    (by linarith only [bad,restore]) left
  change _<y*(3/100)+h*x*(C/x)
  rw [eq];exact right.trans_le (add_le_add_right yc _)

theorem cheap_cut (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (ext : DiscreteCompletion) {w : V I} (hw : capacities w) (S : Finset I)
    (budget : insideCost (matrixOf E) w S≤3/100) : beta (matrixOf E) w≤1/50 := by
  by_cases small : (∑ i,shore w S i)≤1/2
  · exact cheap_smaller E sy ir tf ext hw S small budget
  · have split := congrArg (fun f : V I=>∑ i,f i) (shore_decomposition w S)
    change (∑ i,(shore w S i+shore w Sᶜ i))=∑ i,w i at split
    rw [sum_add_distrib,hw.2] at split
    apply cheap_smaller E sy ir tf ext hw Sᶜ (by linarith)
    simpa [insideCost,add_comm] using budget
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.cut_lottery
#print axioms SparseHalfSuite.Cuts.cheap_smaller
#print axioms SparseHalfSuite.Cuts.cheap_cut
