import Main_BipartiteMask
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

def signedShore (w u : V I) (i : I) := w i*(1+u i)/2
def otherShore (w u : V I) (i : I) := w i*(1-u i)/2
def signedCost (A : M I) (w u : V I) := energy A (signedShore w u)+energy A (otherShore w u)

theorem signed_random_lottery (A : M I) (sy : symm A) (w : V I) (hw : capacities w) {T : ℝ}
    (tp : 0≤T) (failure : T≤beta A w) (π : V Ω) (prob : capacities π) (S : Ω→V I)
    (box : ∀ a i,-1≤S a i ∧ S a i≤1) :
    let m := average π (fun a=>|average w (S a)|)
    2*T≤average π (fun a=>signedCost A w (S a))+(energy A w-4*T)*m-2*T*m^2 := by
  let c a := average w (S a)
  let f a := signedShore w (S a)
  let k a := otherShore w (S a)
  have f0 a i : 0≤f a i := div_nonneg (mul_nonneg (hw.1 i) (by linarith [(box a i).1])) (by norm_num)
  have k0 a i : 0≤k a i := div_nonneg (mul_nonneg (hw.1 i) (by linarith [(box a i).2])) (by norm_num)
  have mf a : (∑ i,f a i)=(1+c a)/2 := by
    change (∑ i,w i*(1+S a i)/2)=(1+(∑ i,w i*S a i))/2
    simp only [mul_add,mul_one,div_eq_mul_inv,←sum_mul,sum_add_distrib,hw.2]
  have mk a : (∑ i,k a i)=(1-c a)/2 := by
    change (∑ i,w i*(1-S a i)/2)=(1-(∑ i,w i*S a i))/2
    simp only [mul_sub,mul_one,div_eq_mul_inv,←sum_mul,sum_sub_distrib,hw.2]
  let big a := if 0≤c a then f a else k a
  let small a := if 0≤c a then k a else f a
  have split a : (fun i=>big a i+small a i)=w := by
    funext i;by_cases sig : 0≤c a <;> simp only [big,small,sig,if_true,if_false,f,k,signedShore,otherShore] <;> ring
  have mb a : (∑ i,big a i)=(1+|c a|)/2 := by
    by_cases sig : 0≤c a <;> first | simp only [big,if_pos sig,abs_of_nonneg sig,mf] | simp only [big,if_neg sig,abs_of_neg (lt_of_not_ge sig),mk,sub_eq_add_neg]
  have ms a : (∑ i,small a i)=(1-|c a|)/2 := by
    by_cases sig : 0≤c a <;> first | simp only [small,if_pos sig,abs_of_nonneg sig,mk] | simp only [small,if_neg sig,abs_of_neg (lt_of_not_ge sig),mf,sub_neg_eq_add]
  have big0 a i : 0≤big a i := by dsimp [big];split <;> first | exact f0 _ _ | exact k0 _ _
  have small0 a i : 0≤small a i := by dsimp [small];split <;> first | exact f0 _ _ | exact k0 _ _
  have pay := random_cut_conversion A sy w tp failure π prob big small (fun a=>|c a|) big0 small0 split (fun _=>abs_nonneg _) mb ms
  have orig (a : Ω) : energy A (big a)+energy A (small a)=signedCost A w (S a) := by
    by_cases sg : 0≤c a <;> simp [big,small,sg,signedCost,f,k,add_comm]
  change 2*T≤average π (fun a=>energy A (big a)+energy A (small a))+_ -_ at pay
  simp_rw [orig] at pay;exact pay

omit [DecidableEq I] in theorem signed_cost_formula (A : M I) (w u : V I) :
    signedCost A w u=(∑ i,w i*(∑ j,A i j*w j*((1+u i*u j)/2)))/2 := by
  change (∑ i,signedShore w u i*(∑ j,A i j*signedShore w u j))/2+
    (∑ i,otherShore w u i*(∑ j,A i j*otherShore w u j))/2=_
  rw [←add_div,←sum_add_distrib]
  congr 1;apply sum_congr rfl;intro i _
  rw [mul_sum,mul_sum,←sum_add_distrib,mul_sum]
  apply sum_congr rfl;intro j _;dsimp [signedShore,otherShore];ring
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.signed_random_lottery
#print axioms SparseHalfSuite.Cuts.signed_cost_formula
