import Main_CubicEdges
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

def adjacentDegree (A : M I) (a : V I) (i : I) := average a (fun v=>A v i*row A a v)

theorem column_mean (A : M I) (sy : symm A) (a : V I) (i : I) :
    average a (fun v=>A v i)=row A a i := by
  change (∑ v,a v*A v i)=∑ v,A i v*a v
  apply sum_congr rfl;intro v _;rw [sy];ring

theorem kernel_gram (A : M I) (sy : symm A) (a : V I) (law : capacities a) (i j : I) :
    let d := row A a
    let k := average a d
    average a (fun v=>centeredKernel A a v i*centeredKernel A a v j)=
      average a (fun v=>A v i*A v j)-adjacentDegree A a i-adjacentDegree A a j+
      average a (fun v=>(d v)^2)-(d i-k)*(d j-k) := by
  intro d k
  let f v := d v-k
  have term v : a v*(centeredKernel A a v i*centeredKernel A a v j)=
      a v*(A v i*A v j)-a v*(A v i*d v)-a v*(A v j*d v)+a v*(d v)^2
      -f i*(a v*A v j)-f j*(a v*A v i)+(f i+f j)*(a v*d v)+(f i*f j)*a v := by
    dsimp [centeredKernel,d,k,f];ring
  change (∑ v,a v*(centeredKernel A a v i*centeredKernel A a v j))=_
  simp only [term,sum_add_distrib,sum_sub_distrib,←mul_sum,law.2,mul_one]
  change _-f i*average a (fun v=>A v j)-f j*average a (fun v=>A v i)+(f i+f j)*k+f i*f j=_
  rw [column_mean A sy a j,column_mean A sy a i]
  change _-f i*d j-f j*d i+(f i+f j)*k+f i*f j=_
  let common := average a (fun v=>A v i*A v j)-adjacentDegree A a i-adjacentDegree A a j+average a (fun v=>(d v)^2)
  change common-f i*d j-f j*d i+(f i+f j)*k+f i*f j=common-(d i-k)*(d j-k)
  dsimp only [f];ring

theorem edge_adjacent_degree (A : M I) (sy : symm A) (a : V I) :
    edgeMean A a (fun p=>adjacentDegree A a p.1)=edgeMean A a (fun p=>row A a p.1*row A a p.2) := by
  rw [edge_left]
  change (∑ i,a i*(row A a i*(∑ j,a j*(A j i*row A a j))))=
      ∑ p : I×I,a p.1*a p.2*A p.1 p.2*(row A a p.1*row A a p.2)
  rw [Fintype.sum_prod_type];simp_rw [mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw [sy j i];ring

theorem cubic_trace (A : M I) (tf : R4Sphere.TF A) (a : V I) (law : capacities a) :
    let d := row A a
    let k := average a d
    let m₂ := average a (fun i=>(d i)^2)
    let S := edgeMean A a (fun p=>d p.1*d p.2)
    edgeMean A a (fun p=>average a (fun v=>centeredKernel A a v p.1*centeredKernel A a v p.2)) =
      -k^3-3*(S-k*m₂) := by
  intro d k m₂ S
  let T (p : I×I) := average a (fun v=>A v p.1*A v p.2)
  let e := adjacentDegree A a
  let l (p : I×I) := d p.1
  let r (p : I×I) := d p.2
  let s (p : I×I) := d p.1*d p.2
  let el (p : I×I) := e p.1
  let er (p : I×I) := e p.2
  let F (p : I×I) := average a (fun v=>centeredKernel A a v p.1*centeredKernel A a v p.2)
  have expansion : F=T-el-er+(fun _=>m₂)-s+(fun p=>k*l p)+(fun p=>k*r p)-(fun _=>k^2) := by
    funext p
    have eq := kernel_gram A tf.symmetry a law p.1 p.2
    change F p=T p-el p-er p+m₂-(l p-k)*(r p-k) at eq
    change F p=T p-el p-er p+m₂-s p+k*l p+k*r p-k^2
    rw [eq];change _=T p-el p-er p+m₂-l p*r p+k*l p+k*r p-k^2;ring
  have edgeL : edgeMean A a l=m₂ := by simpa [l,m₂,d,pow_two] using edge_left A a d
  have edgeR : edgeMean A a r=m₂ := by simpa [r,m₂,d,pow_two] using edge_right A tf.symmetry a d
  have L : edgeMean A a el=S := edge_adjacent_degree A tf.symmetry a
  have R : edgeMean A a er=S := (edge_swap A tf.symmetry a el).trans L
  have tr : edgeMean A a T=0 := common_triangle_zero A tf a
  have scalar (v : V (I×I)) : edgeMean A a (fun p=>k*v p)=k*edgeMean A a v := (edgeMean A a).map_smul k v
  change edgeMean A a F=_
  rw [expansion];simp only [map_add,map_sub,edge_constant,scalar,tr,L,R,edgeL,edgeR]
  change 0-S-S+m₂*k-S+k*m₂+k*m₂-k^2*k=_
  ring
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.column_mean
#print axioms SparseHalfSuite.CubicLaw.kernel_gram
#print axioms SparseHalfSuite.CubicLaw.edge_adjacent_degree
#print axioms SparseHalfSuite.CubicLaw.cubic_trace
