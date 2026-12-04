import Main_ColoredGeoTable
open Finset R3Spectral
namespace SparseHalfSuite.SignatureWeights
open Cuts Minimum
noncomputable section

def mate : Fin 4→Fin 4:=![1,0,3,2]
def edge (i j : Fin 4):Prop:=mate i=j
instance : DecidableRel edge:=fun i j=>inferInstanceAs (Decidable (mate i=j))
def weights (b : ℝ) : V (Fin 4):=![(1-b)/10,b,9*(1-b)/20,9*(1-b)/20]
def profile (b : ℝ) (p : ℝ×ℝ) (i : Fin 4):=weights b i*(if edge 0 i then p.2 else p.1)
def feasible (b : ℝ) : Set (ℝ×ℝ):={p|0≤p.1 ∧ p.1≤1 ∧ 0≤p.2 ∧ p.2≤1 ∧ (∑ i,profile b p i)=1/2}
def charge (b : ℝ) (p : ℝ×ℝ):=energy (matrixOf edge) (profile b p)
def price (y : ℝ):=(41/400)*y^2+y/20

theorem matching_graph : Symmetric edge ∧ Irreflexive edge ∧ PathStructure.TriangleFree edge:=by
  change (∀ i j:Fin 4,edge i j → edge j i) ∧ (∀ i:Fin 4,¬edge i i) ∧
    ∀ i j k : Fin 4,edge i j → edge j k → ¬edge k i
  decide +kernel

theorem matching_capacity {b : ℝ} (pos : 0<b) (hi : b<1/2) : capacities (weights b) ∧ ∀ i,0<weights b i:=by
  have p (i : Fin 4) : 0<weights b i:=by fin_cases i <;> norm_num [weights] <;> linarith
  refine ⟨⟨fun i=>(p i).le,?_⟩,p⟩
  simp [weights,Fin.sum_univ_succ];ring

theorem cost_and_mass (b : ℝ) (p : ℝ×ℝ) :
    (∑ i,profile b p i)=(1-b)*p.1+b*p.2 ∧
    charge b p=(81/400)*((1-b)*p.1)^2+(1/10)*((1-b)*p.1)*(b*p.2) := by
  constructor <;> simp +decide [charge,energy,R4Rounding.cost,form,row,matrixOf,profile,edge,mate,weights,Fin.sum_univ_succ] <;> ring

theorem unique_reference_mass {b : ℝ} (pos : 0<b) (hi : b<1/2) :
    let q : ℝ×ℝ:=((1/2-b)/(1-b),1)
    q∈feasible b ∧ ∀ p∈feasible b,charge b q≤charge b p ∧ (charge b p=charge b q → b*p.2=b) := by
  intro q
  have den : 0<1-b:=by linarith
  have xq : (1-b)*q.1=1/2-b:=by dsimp only [q];field_simp;ring
  have qok : q∈feasible b:=by
    refine ⟨div_nonneg (by linarith) den.le,(div_le_one den).mpr (by linarith),by norm_num,by norm_num,?_⟩
    rw [(cost_and_mass b q).1,xq];change 1/2-b+b*1=1/2;ring
  have exactPrice (p : ℝ×ℝ) (h : p∈feasible b):charge b p=price ((1-b)*p.1):=by
    have mass:=(cost_and_mass b p).1.symm.trans h.2.2.2.2
    rw [(cost_and_mass b p).2,show b*p.2=1/2-(1-b)*p.1 by linarith only [mass]]
    unfold price;ring
  refine ⟨qok,?_⟩
  intro p hp
  let y:=(1-b)*p.1
  let l:=1/2-b
  have lb:0≤l:=by dsimp only [l];linarith
  have mass:y+b*p.2=1/2:=(cost_and_mass b p).1.symm.trans hp.2.2.2.2
  have room:l≤y:=by dsimp only [l];linarith only [mass,mul_le_mul_of_nonneg_left hp.2.2.2.1 pos.le]
  have idn:charge b p-charge b q=(y-l)*((41/400)*(y+l)+1/20):=by
    rw [exactPrice p hp,exactPrice q qok,xq];change price y-price l=_;unfold price;ring
  have slope:0<(41/400)*(y+l)+1/20:=by nlinarith only [lb,room]
  refine ⟨sub_nonneg.mp (idn ▸ mul_nonneg (sub_nonneg.mpr room) slope.le),?_⟩
  intro eq
  have vanish:(y-l)*((41/400)*(y+l)+1/20)=0:=by linarith only [eq,idn]
  have same:=sub_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_right slope.ne')
  dsimp only [l] at same;linarith only [mass,same]

theorem irrational_cell_mass {b : ℝ} (pos : 0<b) (hi : b<1/2) (irr : ∀ r : ℚ,b≠(r:ℝ))
    {p : ℝ×ℝ} (hp : p∈feasible b) (opt : IsMinOn (charge b) (feasible b) p) :
    ∀ r : ℚ,b*p.2≠(r:ℝ) := by
  obtain ⟨hq,H⟩:=unique_reference_mass pos hi
  obtain ⟨bound,eq⟩:=H p hp
  rw [eq (le_antisymm (isMinOn_iff.mp opt _ hq) bound)]
  exact irr
end
end SparseHalfSuite.SignatureWeights
#print axioms SparseHalfSuite.SignatureWeights.matching_graph
#print axioms SparseHalfSuite.SignatureWeights.matching_capacity
#print axioms SparseHalfSuite.SignatureWeights.cost_and_mass
#print axioms SparseHalfSuite.SignatureWeights.unique_reference_mass
#print axioms SparseHalfSuite.SignatureWeights.irrational_cell_mass
