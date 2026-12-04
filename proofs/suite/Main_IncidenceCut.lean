import Main_IncidenceBudget
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem incidence_fubini (π : V X) (p : capacities π) (ν d : V Y) (R : X→Y→ℝ) (r : ℝ) :
    average π (fun b=>average ν (fun i=>incidenceCost r (d i) (R b i)))=
    average ν (fun i=>incidenceCost r (d i) (average π (fun b=>R b i))) := by
  rw [avg_swap];congr 1;funext i
  let l:=lowDeviation r (d i);let h:=highDeviation r (d i)
  have f b : π b*incidenceCost r (d i) (R b i)=π b*h+(l-h)*(π b*R b i) := by
    unfold incidenceCost;dsimp [l,h];ring
  change (∑ b,π b*incidenceCost r (d i) (R b i))=_
  simp only [f,sum_add_distrib,←sum_mul,←mul_sum,p.2,one_mul]
  change h+(l-h)*average π (fun b=>R b i)=average π (fun b=>R b i)*l+(1-average π (fun b=>R b i))*h
  ring

theorem incidence_secant {r m c G D J : ℝ} (cp : 0≤c) (cJ : c≤J)
    (dp : 0≤D) (gp : 0≤G) (gu : G≤2*D) (eq : G=D+r*m/2+J) :
    D*r*max 0 m≤max 0 (D-c)*G := by
  by_cases positive : 0≤m
  · rw [max_eq_right positive]
    have left := mul_le_mul_of_nonneg_left (show r*m≤2*(G-D-c) by linarith only [cJ,eq]) dp
    have product:=mul_nonneg (add_nonneg dp cp) (sub_nonneg.mpr gu)
    have cap:=mul_le_mul_of_nonneg_right (le_max_right 0 (D-c)) gp
    nlinarith only [left,product,cap]
  · rw [max_eq_left (le_of_not_ge positive),mul_zero];exact mul_nonneg (le_max_left _ _) gp

variable {I : Type} [Fintype I] [DecidableEq I]

theorem physical_incidence (A : M I) (tf : R4Sphere.TF A) (ν : V I) (law : capacities ν) (b : I) :
    let d:=row A ν
    let r:=average ν d
    let m:=2*average ν (A b)-1
    let D:=average ν (fun i=>highDeviation r (d i))
    let J:=energy A (fun j=>ν j-neighborMass A ν b j)
    let G:=average ν (fun j=>incidenceCost r (d j) (A b j))
    0≤G ∧ G≤2*D ∧ G=D+r*m/2+J ∧ r*m+2*J≤G := by
  intro d r m D J G
  have within i : A b i∈Set.Icc 0 1 := by rcases tf.entries b i with h|h <;> simp [h]
  have pay:=incidence_account ν d (A b) law within
  have actual : J=r/2-average ν (fun i=>d i*A b i) := by
    rw [show J=energy A (fun j=>ν j-neighborMass A ν b j) from rfl,uncovered_energy A tf ν b]
    unfold residual;congr 1
    change (∑ i,ν i*d i*A b i)=∑ i,ν i*(d i*A b i)
    simp only [mul_assoc]
  rw [actual];exact pay
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.incidence_fubini
#print axioms SparseHalfSuite.Cuts.incidence_secant
#print axioms SparseHalfSuite.Cuts.physical_incidence
