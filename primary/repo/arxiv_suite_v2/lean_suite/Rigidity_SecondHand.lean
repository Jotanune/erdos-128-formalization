import Rigidity_SecondResidual
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.SecondOccurrence
open Minimum PathStructure DegreeReduction
noncomputable section

def label : Fin 5→Fin 25:=![0,9,21,22,20]
def model : M (Fin 25):=matrixOf (fun i j=>Disjoint (pattern i) (pattern j))
def sparse (i j : Fin 5) : Bool := ((i==0)&&(j==1))||((i==1)&&(j==0))||((i==2)&&(j==3))||((i==3)&&(j==2))
def hand (a l : ℝ) : V (Fin 5):=![a,a,a,1/6-a,l]
theorem five_sites : Function.Injective label ∧ ∀ i j,decide (Disjoint (pattern (label i)) (pattern (label j)))=sparse i j := by decide +kernel

theorem five_price (a l : ℝ) : energy model (push label (hand a l))=a/6 := by
  rw [push_energy]
  have graph : (fun i j=>model (label i) (label j))=(fun i j=>if sparse i j=true then (1:ℝ) else 0) := by
    funext i j;rw [←five_sites.2];simp [model,matrixOf]
  rw [graph]
  simp only [energy,R4Rounding.cost,form,row,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change (a*(0*a+(1*a+(0*a+(0*(1/6-a)+(0*l+0)))))+(a*(1*a+(0*a+(0*a+(0*(1/6-a)+(0*l+0)))))+(a*(0*a+(0*a+(0*a+(1*(1/6-a)+(0*l+0)))))+((1/6-a)*(0*a+(0*a+(1*a+(0*(1/6-a)+(0*l+0)))))+(l*(0*a+(0*a+(0*a+(0*(1/6-a)+(0*l+0)))))+0)))))/2=a/6
  ring

theorem offered (p : V (Fin 25)) (law : capacities p) {l a : ℝ}
    (l0 : 1/9≤l) (l1 : l≤1/6) (defA : a=(1/3-l)/2) (anchors : p 0=a ∧ p 9=a ∧ p 21=a ∧ p 22=a ∧ p 20=l) :
    beta model p≤1/54 := by
  have a0 : 0≤a:=by linarith
  have h0 : 0≤1/6-a:=by linarith
  have cap : 1/6-a≤a:=by linarith
  have localBox (k : Fin 5) : 0≤hand a l k ∧ hand a l k≤p (label k) := by
    rcases anchors with ⟨p0,p9,p21,p22,p20⟩
    fin_cases k
    · change 0≤a ∧ a≤p 0;rw [p0];exact ⟨a0,le_rfl⟩
    · change 0≤a ∧ a≤p 9;rw [p9];exact ⟨a0,le_rfl⟩
    · change 0≤a ∧ a≤p 21;rw [p21];exact ⟨a0,le_rfl⟩
    · change 0≤1/6-a ∧ 1/6-a≤p 22;rw [p22];exact ⟨h0,cap⟩
    · change 0≤l ∧ l≤p 20;rw [p20];exact ⟨by linarith,le_rfl⟩
  have atSite (k : Fin 5) : push label (hand a l) (label k)=hand a l k := by simp [push,five_sites.1.eq_iff]
  have boxed (j : Fin 25) : 0≤push label (hand a l) j ∧ push label (hand a l) j≤p j := by
    by_cases hit : ∃ k,label k=j
    · obtain ⟨k,rfl⟩:=hit;rw [atSite];exact localBox k
    · have off : ∀ k,label k≠j:=fun k h=>hit ⟨k,h⟩
      simp [push,off,law.1]
  have quota : ∑ j,push label (hand a l) j=1/2 := by rw [push_mass];norm_num [hand,Fin.sum_univ_succ];linarith
  exact (beta_le law ⟨boxed,quota⟩).trans ((five_price a l).trans_le (by linarith))

theorem residual_half {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) {t : Fin 12→I} {φ : I→Fin 25} (m : PatternMap E t φ)
    (w : V I) (law : capacities w) (positive : ∀ x,0<w x) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3)
    (none : ∀ i x y,φ x=left i → φ y=right i → ¬E x y) (small : push φ w 20≤1/6) : beta (matrixOf E) w≤1/54 := by
  have hom (x y : I) : matrixOf E x y≤model (φ x) (φ y) := by
    by_cases h : E x y
    · simp [matrixOf,model,h,m.edge _ _ h]
    · simp only [matrixOf,model,if_neg h];split_ifs <;> norm_num
  obtain ⟨p0,p9,p21,p22,_,_,_,floor⟩:=residual_weights sy m w law positive reg high none
  exact (hom_bound φ hom law).trans (offered _ (push_capacity φ law) floor small rfl ⟨p0,p9,p21,p22,rfl⟩)
end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.five_sites
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.five_price
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.offered
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.residual_half

