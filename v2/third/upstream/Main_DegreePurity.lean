import Main_BipartiteMask
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Purity of the specific cut supplied by a root, retaining its own residual m.
No spectral sign, nonzero-degree assumption on isolated sites, or independence of the
other cuts is needed. The two reference distributions are the actual finite laws. -/
theorem degree_purity (π : V X) (p : capacities π) (ν : V Y) (v : capacities ν) (positive : ∀ i,0<ν i)
    (R : X→Y→Bool) (A : Y→Y→Bool) (sy : ∀ i j,A i j=A j i) (side : Y→Bool)
    (triangle : ∀ i j,A i j=true → ∀ a,¬(R a i=true ∧ R a j=true))
    {D : ℝ} (largest : ∀ i,row (fun i j=>bit (A i j)) ν i≤D) :
    let G i j := bit (A i j)
    let d := row G ν
    let r := pairSum ν G
    let B := across A side
    let K := gram π (fun b i=>signedBit (R b i))
    let Jmean := pairSum ν (fun i j=>G i j*average π (fun a=>neither R a i j))/2
    let m := pairSum ν (fun i j=>G i j-bit (B i j))/2
    0≤r-2*m-4*Jmean →
      2*(r-2*m-4*Jmean)^2≤(1-2*m/D)*pairSum ν (fun i j=>d i*(K i j)^2) := by
  intro G d r B K Jmean m sign
  let g i := Real.sqrt (d i)
  let H := pairSum ν (fun i j=>if B i j then (g i*g j)⁻¹ else 0)
  let Q := pairSum ν (fun i j=>g i*g j*(K i j)^2)
  let Qd := pairSum ν (fun i j=>d i*(K i j)^2)
  have gs : symm G := fun i j=>congrArg bit (sy i j)
  have binary i j : G i j=0 ∨ G i j=1 := by cases h : A i j <;> simp [G,bit,h]
  have gzero i j : 0≤G i j := by rcases binary i j with h|h <;> simp [h]
  have d0 i : 0≤d i := sum_nonneg fun j _=>mul_nonneg (gzero i j) (v.1 j)
  have dg i : (g i)^2=d i := Real.sq_sqrt (d0 i)
  have marked i j (e : B i j=true) : A i j=true ∧ side i≠side j := by simpa [B,across] using e
  have adj i j (e : B i j=true) : G i j=1 := by simp [G,bit,(marked i j e).1]
  have occupied i j (e : A i j=true) : 0<d i := by
    have le := single_le_sum (s:=univ) (f:=fun k=>G i k*ν k) (fun k _=>mul_nonneg (gzero i k) (v.1 k)) (mem_univ j)
    change G i j*ν j≤d i at le
    rw [show G i j=1 by simp [G,bit,e],one_mul] at le;exact (positive j).trans_le le
  have gp i j (e : B i j=true) : 0<g i*g j := by
    have edge := (marked i j e).1
    exact mul_pos (Real.sqrt_pos.mpr (occupied _ _ edge)) (Real.sqrt_pos.mpr (occupied _ _ ((sy j i).trans edge)))
  let tr := pairSum ν (fun i j=>if B i j then K i j else 0)
  have gain : r-2*m-4*Jmean≤ -tr := trace_deficit π p ν v.1 R A side triangle
  have w : 2*tr^2≤H*Q := weighted_trace π p.1 _ ν g v.1 (fun i=>Real.sqrt_nonneg _) side B (fun i j h=>(marked i j h).2) gp
  have same i j : (if B i j then (g i*g j)⁻¹ else 0)=bit (B i j)/(Real.sqrt (d i)*Real.sqrt (d j)) := by cases h : B i j <;> simp [bit,g,h]
  have loss := normalized_loss ν v positive G gs binary B adj largest
  have cap : H≤1-2*m/D := by
    dsimp only [H];simp_rw [same]
    change pairSum ν (fun i j=>bit (B i j)/(Real.sqrt (d i)*Real.sqrt (d j)))+pairSum ν (fun i j=>G i j-bit (B i j))/D≤1 at loss
    rw [show 2*m=pairSum ν (fun i j=>G i j-bit (B i j)) by dsimp only [m];ring];linarith only [loss]
  have H0 : 0≤H := by apply sum_nonneg;intro e _;exact mul_nonneg (mul_nonneg (v.1 _) (v.1 _)) (ite_nonneg (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) le_rfl)
  have Qd0 : 0≤Qd := by apply sum_nonneg;intro e _;exact mul_nonneg (mul_nonneg (v.1 _) (v.1 _)) (mul_nonneg (d0 _) (sq_nonneg _))
  have symK : symm K := by intro i j;unfold K gram;congr 1;funext b;ring
  have comp : Q≤Qd := by
    have upper := gram_degree_upper ν g v.1 K symK
    simp_rw [dg] at upper;exact upper
  have product := (mul_le_mul_of_nonneg_left comp H0).trans (mul_le_mul_of_nonneg_right cap Qd0)
  have sq := mul_self_le_mul_self sign gain
  change _≤(1-2*m/D)*Qd
  nlinarith only [sq,w.trans product]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.degree_purity
