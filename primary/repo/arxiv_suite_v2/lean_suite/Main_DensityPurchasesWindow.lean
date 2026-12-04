import Main_DensityPurchasesTrace
import Main_DensityPurchasesWindowScalar
import Rigidity_ThreeBlocks
open Finset R3Spectral
namespace SparseHalfSuite.DensityWindow
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem smaller_cut (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w) (S : Finset I)
    (mode : Bool) (domain : Band mode (energy A w)) (budget : insideCost A w S≤cap mode (energy A w))
    (small : (∑ i,shore w S i)≤1/2) : beta A w<T := by
  let X:=shore w S
  let Y:=shore w Sᶜ
  let x:=∑ i,X i
  let p:=energy A w
  let u:=energy A X
  let j:=energy A Y
  let C:=form A X Y
  have x0:=shore_nonneg hw S
  have y0:=shore_nonneg hw Sᶜ
  have join:=shore_decomposition w S
  have split (i : I) : w i=X i+Y i := (congrFun join i).symm
  have ym : (∑ i,Y i)=1-x := by
    have e:=congrArg (fun f : V I=>∑ i,f i) join
    change (∑ i,(X i+Y i))=∑ i,w i at e
    rw [sum_add_distrib,hw.2] at e;change x+(∑ i,Y i)=1 at e;linarith
  have mass : p=u+j+C := by
    have e:=R4Rounding.splitCost A tf.symmetry X Y 1 1
    change energy A (fun i=>1*X i+1*Y i)=_ at e
    simpa only [one_mul,one_pow,mul_one,show (fun i=>X i+Y i)=w from join] using e
  have bill : u+j≤cap mode p:=budget
  have lim:=band_bounds domain
  by_cases balanced : x=1/2
  · have bx : X∈halves w:=⟨fun i=>⟨x0 i,by rw [split];linarith only [y0 i]⟩,balanced⟩
    have byy : Y∈halves w:=⟨fun i=>⟨y0 i,by rw [split];linarith only [x0 i]⟩,by rw [ym,balanced];norm_num⟩
    have upperx : beta A w≤u:=beta_le hw bx
    have uppery : beta A w≤j:=beta_le hw byy
    unfold T;linarith only [upperx,uppery,bill,lim.2]
  rcases select_trace A tf hw X Y x0 y0 split (x:=x) rfl lim.1 (by change p-cap mode p≤C;linarith only [bill,mass])
    with ok | ⟨a,xp,trace,room,short,D,box,dm,ind⟩
  · exact ok
  let h:=1/2-x
  let s:=1/2-a
  let n:=1-x-a
  have hp : 0<h:=sub_pos.mpr (lt_of_le_of_ne small balanced)
  have sp : 0<s:=sub_pos.mpr short
  have ns : n=s+h:=by dsimp [n,s,h];ring
  have np : 0<n:=by linarith
  obtain ⟨r,law,sh⟩:=residual_law np (fun i=>(box i).2) dm ym (show n=(1-x)-a by rfl)
  have joined i : w i=X i+D i+n*r i:=by rw [split,sh,add_assoc]
  have pay:=residual_invoices A tf hw X D r x0 (fun i=>(box i).1) law (x:=x) rfl dm joined ind
    (by dsimp [h];ring) (by dsimp [s];ring) ns hp sp room
  let J:=n^2*energy A r
  let z:=form A X D
  have jr : j=J+n*form A D r := by
    have e:=R4Rounding.splitCost A tf.symmetry D r 1 n
    change energy A (fun i=>1*D i+n*r i)=1^2*energy A D+n^2*energy A r+1*n*form A D r at e
    simpa only [one_mul,ind,mul_zero,zero_add,←funext sh] using e
  have cr : C=z+n*form A X r := by
    have e:=form_add_right A X D r 1 n
    simpa only [one_mul,←funext sh] using e
  obtain ⟨d,v,d0,vmin,saving,p1,p2,e1,e2⟩:=pay
  change _≤J+n*form A D r-h*((J+n*form A D r)-J)/a at p1
  change _≤(J+n*form A D r)*s/n-h*J*s/n^2 at p2
  change _≤u+(h/n)^2*J+h*((z+n*form A X r)-z)/n at e2
  rw [←jr] at p1 p2
  rw [←cr] at e2
  have nn i k : 0≤A i k:=by rcases tf.entries i k with v|v <;> simp [v]
  have u0 : 0≤u:=div_nonneg (Deletion.nonnegative_form A nn X X x0 x0) (by norm_num)
  exact scalar_screen domain xp hp sp room trace (by dsimp [h];ring) (by dsimp [s];ring)
    ns mass bill u0 d0 vmin saving p1 p2 e1 e2

theorem screen_from_cut (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w)
    (S : Finset I) (mode : Bool)
    (density : if mode then 1243/10000≤energy A w ∧ energy A w≤13/100
                else 13/100≤energy A w ∧ energy A w≤7/50)
    (budget : insideCost A w S≤cap mode (energy A w)) : beta A w<T := by
  by_cases small : (∑ i,shore w S i)≤1/2
  · exact smaller_cut A tf hw S mode density budget small
  have join:=congrArg (fun f : V I=>∑ i,f i) (shore_decomposition w S)
  change (∑ i,(shore w S i+shore w Sᶜ i))=∑ i,w i at join
  rw [sum_add_distrib,hw.2] at join
  exact smaller_cut A tf hw Sᶜ mode density (by simpa [insideCost,add_comm] using budget) (by linarith)

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.smaller_cut
#print axioms SparseHalfSuite.DensityWindow.screen_from_cut
