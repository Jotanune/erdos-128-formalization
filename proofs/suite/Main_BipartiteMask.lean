import Main_DegreeNormalization
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

def bit (a : Bool) : ℝ := if a then 1 else 0
def signedBit (a : Bool) : ℝ := 2*bit a-1
def neither (R : X→Y→Bool) (a : X) (i j : Y) := bit (!(R a i) && !(R a j))
def across (A : Y→Y→Bool) (s : Y→Bool) (i j : Y) := A i j && (s i != s j)

omit [Fintype Y] in theorem edge_correlation (π : V X) (prob : capacities π) (R : X→Y→Bool) (i j : Y)
    (disjoint : ∀ a,¬(R a i=true ∧ R a j=true)) :
    gram π (fun a z=>signedBit (R a z)) i j= -1+2*average π (fun a=>neither R a i j) := by
  have point a : signedBit (R a i)*signedBit (R a j)= -1+2*neither R a i j := by
    have d := disjoint a
    cases h : R a i <;> cases k : R a j <;> simp [h,k,signedBit,bit,neither] at d ⊢ <;> norm_num
  have eq : (fun a=>signedBit (R a i)*signedBit (R a j))=
        (fun _ : X=>(-1:ℝ))+(fun a=>2*neither R a i j) := by funext a;exact point a
  unfold gram;rw [eq,map_add,avg_constant π prob,avg_scale]

theorem trace_deficit (π : V X) (prob : capacities π) (ν : V Y) (non : ∀ i,0≤ν i)
    (R : X→Y→Bool) (A : Y→Y→Bool) (s : Y→Bool)
    (triangle : ∀ i j,A i j=true → ∀ a,¬(R a i=true ∧ R a j=true)) :
    let G i j := bit (A i j)
    let B := across A s
    let K := gram π (fun a z=>signedBit (R a z))
    let Jmean := pairSum ν (fun i j=>G i j*average π (fun a=>neither R a i j))/2
    let m := pairSum ν (fun i j=>G i j-bit (B i j))/2
    pairSum ν G-2*m-4*Jmean≤ -pairSum ν (fun i j=>if B i j then K i j else 0) := by
  let G i j := bit (A i j)
  let B := across A s
  let K := gram π (fun a z=>signedBit (R a z))
  let p i j := average π (fun a=>neither R a i j)
  have p0 i j : 0≤p i j := by apply sum_nonneg;intro a _;apply mul_nonneg (prob.1 _);dsimp [neither,bit];split <;> norm_num
  have point i j : (if B i j then K i j else 0)≤(G i j-bit (B i j))-G i j+2*(G i j*p i j) := by
    by_cases h : B i j=true
    · have e : A i j=true := by by_contra no;simp [B,across,no] at h
      have corr := edge_correlation π prob R i j (triangle i j e)
      simp [G,K,p,h,e,bit,corr]
    · have b : bit (B i j)=0 := by simp [bit,h]
      have g0 : 0≤G i j := by dsimp [G,bit];split <;> norm_num
      simp only [if_neg h,b,sub_zero,sub_self,zero_add]
      exact mul_nonneg (by norm_num) (mul_nonneg g0 (p0 i j))
  have b := pair_order ν non point
  have lin (e : Y×Y) : ν e.1*ν e.2*((G e.1 e.2-bit (B e.1 e.2))-G e.1 e.2+2*(G e.1 e.2*p e.1 e.2))=
      ν e.1*ν e.2*(G e.1 e.2-bit (B e.1 e.2))-ν e.1*ν e.2*G e.1 e.2+2*(ν e.1*ν e.2*(G e.1 e.2*p e.1 e.2)) := by ring
  change pairSum ν G-2*(pairSum ν (fun i j=>G i j-bit (B i j))/2)-4*(pairSum ν (fun i j=>G i j*p i j)/2)≤ -pairSum ν _
  unfold pairSum at b ⊢;simp_rw [lin] at b;rw [sum_add_distrib,sum_sub_distrib,←mul_sum] at b
  linarith only [b]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.edge_correlation
#print axioms SparseHalfSuite.Cuts.trace_deficit
