import Main_RegionalPair
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {M : M I} {w : V I}

def weight (p : V I) := ∑ i,p i

theorem triple_bill (sym : symm M) (p q r : V I)
    (pc : energy M p=0) (qc : energy M q=0) (rc : energy M r=0) (qr : form M q r=0) :
    energy M (fun i=>p i+q i+r i)=form M q p+form M r p := by
  have two := R4Rounding.splitCost M sym p q 1 1
  have three := R4Rounding.splitCost M sym (fun i=>p i+q i) r 1 1
  have cross := form_add_left M p q r 1 1
  simp only [one_mul,one_pow] at two three cross
  change energy M _=energy M p+energy M q+form M p q at two
  change energy M _=energy M _+energy M r+_ at three
  rw [three,two,cross,pc,qc,rc,qr,form_symm sym p q,form_symm sym p r];ring

/-- Pair the second component with the traces in the cheaper of its two orientations. -/
theorem cheaper_pair (sym : symm M) (nn : ∀ i j,0≤M i j) (hw : capacities w) {d : ℝ} (d0 : 0≤d)
    (deg : ∀ i,row M w i≤d) (C D A B F G : V I)
    (nonneg : ∀ i,0≤C i ∧ 0≤D i ∧ 0≤A i ∧ 0≤B i ∧ 0≤F i ∧ 0≤G i)
    (space : ∀ i,C i+D i+A i+B i+F i+G i≤w i)
    (ind : energy M C=0 ∧ energy M D=0 ∧ energy M A=0 ∧ energy M B=0 ∧
      energy M F=0 ∧ energy M G=0)
    (nocross : form M A F=0 ∧ form M A G=0 ∧ form M B F=0 ∧ form M B G=0) :
    let r := 1-(weight C+weight D+weight A+weight B+weight F+weight G)
    let h := |weight C-weight D|+|weight B-weight A|+|weight F-weight G|
    beta M w≤(form M B C+form M A D)/2+
      (form M F C+form M G D+form M F D+form M G C)/4+d*(r+h)/4 := by
  dsimp only
  let r := 1-(weight C+weight D+weight A+weight B+weight F+weight G)
  let h := |weight C-weight D|+|weight B-weight A|+|weight F-weight G|
  obtain ⟨cz,dz,az,bz,fz,gz⟩ := ind
  obtain ⟨af,ag,bf,bg⟩ := nocross
  have one (J K : V I) (j0 : ∀ i,0≤J i) (k0 : ∀ i,0≤K i)
      (jk : ∀ i,J i+K i=F i+G i) (jkabs : |weight J-weight K|=|weight F-weight G|)
      (ej : energy M J=0) (ek : energy M K=0) (bj : form M B J=0) (ak : form M A K=0) :
      beta M w≤(form M B C+form M A D+form M J C+form M K D)/2+d*(r+h)/4 := by
    let P (i : I) := C i+B i+J i
    let Q (i : I) := D i+A i+K i
    let U (i : I) := w i-(P i+Q i)
    have sum (i : I) : P i+Q i+U i=w i := by dsimp [U];ring
    have a (i : I) : 0≤P i := by obtain ⟨hc,_,_,hb,_⟩ := nonneg i;dsimp [P];linarith only [hc,hb,j0 i]
    have b (i : I) : 0≤Q i := by obtain ⟨_,hd,ha,_⟩ := nonneg i;dsimp [Q];linarith only [hd,ha,k0 i]
    have c (i : I) : 0≤U i := by dsimp [U,P,Q];linarith only [space i,jk i]
    have masses : weight J+weight K=weight F+weight G := by
      unfold weight;rw [←sum_add_distrib,←sum_add_distrib];exact sum_congr rfl fun i _=>jk i
    have res : (∑ i,U i)=r := by simp only [U,P,Q,sum_sub_distrib,sum_add_distrib,hw.2,r,weight] at *;linarith only [masses]
    have im : |(∑ i,P i)-∑ i,Q i|≤h := by
      have calcAbs : (∑ i,P i)-(∑ i,Q i)=(weight C-weight D)+(weight B-weight A)+(weight J-weight K) := by
        simp only [P,Q,weight,sum_add_distrib];ring
      rw [calcAbs];dsimp only [h];rw [←jkabs]
      exact (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
    have charge := mul_le_mul_of_nonneg_left (add_le_add_left im r) d0
    have bd := round_pair sym nn hw deg P Q U a b c sum
    rw [res,show energy M P=_ from triple_bill sym C B J cz bz ej bj,
      show energy M Q=_ from triple_bill sym D A K dz az ek ak] at bd
    linarith only [bd,charge]
  have first := one F G (fun i=>(nonneg i).2.2.2.2.1) (fun i=>(nonneg i).2.2.2.2.2)
    (fun _=>rfl) rfl fz gz bf ag
  have second := one G F (fun i=>(nonneg i).2.2.2.2.2) (fun i=>(nonneg i).2.2.2.2.1)
    (fun i=>add_comm ..) (abs_sub_comm ..) gz fz bg af
  change beta M w≤_+_+d*(r+h)/4
  linarith only [first,second]
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.triple_bill
#print axioms SparseHalfSuite.TraceCut.cheaper_pair

