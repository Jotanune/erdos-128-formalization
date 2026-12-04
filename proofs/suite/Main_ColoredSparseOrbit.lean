import Main_ColoredOrbitHistogram
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

def sparseList {α:Type} (rows:List (Nat×α)) (v:α→Int):Column:=
  rows.filterMap (fun (i,a)=>if v a=0 then none else some (i,v a))

theorem sparse_numerator {α:Type} (rows:List (Nat×α)) (v:α→Int) (k:Nat):
    incidence k (sparseList rows v)=(rows.map (fun p=>if p.1=k then v p.2 else 0)).sum:=by
  induction rows with
  | nil=>rfl
  | cons p ys ih=>
    rcases p with ⟨j,a⟩
    by_cases zero:v a=0 <;> by_cases eq:j=k <;> simp [sparseList,zero,eq,incidence] at ih ⊢ <;> exact ih

theorem absent_numerator {α:Type} (rows:List (Nat×α)) (v:α→Int) (k:Nat) (missing:k∉rows.map Prod.fst):
    incidence k (sparseList rows v)=0:=by
  rw [sparse_numerator]
  induction rows with
  | nil=>rfl
  | cons a t ih=>
    have h:a.1≠k ∧ k∉t.map Prod.fst:=by simpa [eq_comm] using missing
    simp [h,ih h.2]

theorem present_numerator {α:Type} (rows:List (Nat×α)) (v:α→Int) (k:Nat) (f:α)
    (nodup:(rows.map Prod.fst).Nodup) (entry:(k,f)∈rows):incidence k (sparseList rows v)=v f:=by
  induction rows with
  | nil=>contradiction
  | cons a t ih=>
    rw [List.map_cons,List.nodup_cons] at nodup
    rcases a with ⟨j,b⟩
    rcases List.mem_cons.mp entry with head|tail
    · have h:j=k ∧ b=f:=by simpa only [Prod.mk.injEq] using head.symm
      rcases h with ⟨rfl,rfl⟩
      have off:=absent_numerator t v j nodup.1
      simp only [sparse_numerator] at off ⊢
      simp [off]
    · have occurs:k∈t.map Prod.fst:=List.mem_map.mpr ⟨(k,f),tail,rfl⟩
      have neq:j≠k:=fun h=>nodup.1 (h.symm▸occurs)
      have found:=ih nodup.2 tail
      simp only [sparse_numerator] at found ⊢
      simp [neq,found]

theorem scale_numerator (c:Column) (m:Nat→Int) (k:Nat):
    incidence k (c.map (fun (j,v)=>(j,m j*v)))=m k*incidence k c:=by
  induction c with
  | nil=>simp [incidence]
  | cons p c ih=>
    rcases p with ⟨j,u⟩
    by_cases eq:j=k <;> simp [incidence,List.map_map,Function.comp_def,eq,mul_add] at ih ⊢ <;> exact ih

theorem filtered_scale (c:Column) (m:Nat→Int) (k:Nat):
    incidence k (c.filterMap (fun (j,v)=>if m j=0 then none else some (j,m j*v)))=m k*incidence k c:=by
  induction c with
  | nil=>simp [incidence]
  | cons p c ih=>
    rcases p with ⟨j,v⟩
    by_cases eq:j=k <;> by_cases z:m j=0 <;> simp_all [incidence,List.map_map,Function.comp_def,mul_add]
end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.sparse_numerator
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.absent_numerator
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.present_numerator
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.scale_numerator
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.filtered_scale
