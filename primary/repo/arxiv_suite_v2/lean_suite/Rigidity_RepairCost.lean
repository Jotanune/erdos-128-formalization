import Rigidity_RepairSites
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

theorem repair_site_cost (g : WindowGraph) (w : V g.Sites) (hw : capacities w) (T : Finset g.Sites) (r : g.Sites) :
    let φ i:=if i∈T then r else i
    let G:=g.cloneSites φ
    beta (matrixOf g.rel) w≤beta (matrixOf G.rel) w+value w T/2 := by
  intro φ G
  let A:=matrixOf g.rel
  let H:=matrixOf G.rel
  let u (i : g.Sites):ℝ:=if i∈T then 1 else 0
  have cmp (i j : g.Sites) : A i j≤H i j+(u i+u j) := by
    have non : 0≤H i j:=by unfold H matrixOf;split <;> norm_num
    have cap : A i j≤1:=by unfold A matrixOf;split <;> norm_num
    by_cases inI : i∈T <;> by_cases inJ : j∈T
    · simp [u,inI,inJ];linarith
    · simp [u,inI,inJ];linarith
    · simp [u,inI,inJ];linarith
    · have eq : H i j=A i j:=by change matrixOf g.rel (φ i) (φ j)=_;simp [φ,inI,inJ,A]
      simp [u,inI,inJ,eq]
  obtain ⟨f,feas,opt,_⟩:=optimum (ι:=g.Sites) H hw
  have price (i : g.Sites) : row A f i≤row H f i+u i*(∑ j,f j)+value f T := by
    have y:=sum_le_sum (s:=univ) (fun j _=>mul_le_mul_of_nonneg_right (cmp i j) (feas.1 j).1)
    have bill : (∑ j,u j*f j)=value f T:=by simp [u,ite_mul,value,←sum_filter]
    simpa only [add_mul,sum_add_distrib,←mul_sum,bill,row,add_assoc] using y
  have total:=sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (price i) (feas.1 i).1)
  have receipt : (∑ i,f i*u i)=value f T:=by simp [u,mul_ite,value,←sum_filter]
  simp only [feas.2,mul_add,←mul_assoc,sum_add_distrib,←sum_mul] at total
  change (∑ i : g.Sites,f i*row A f i)≤(∑ i : g.Sites,f i*row H f i)+(∑ i : g.Sites,f i*u i)*(1/2)+(1/2)*value f T at total
  rw [receipt] at total
  have bound : value f T≤value w T:=sum_le_sum fun i _=>(feas.1 i).2
  have compare : energy A f≤energy H f+value w T/2:=by
    change (∑ i,f i*row A f i)/2≤(∑ i,f i*row H f i)/2+_
    linarith only [total,bound]
  rw [←opt];exact (beta_le hw feas).trans compare
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.repair_site_cost
