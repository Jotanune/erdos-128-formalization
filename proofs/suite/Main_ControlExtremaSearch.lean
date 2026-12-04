import Main_ControlExtremaPrices
namespace SparseHalfSuite.ControlExtrema
variable {I : Type}

def stopTest (c p : I→ℕ) (need bill q : ℕ) (sites : List I) : Bool :=
  decide (q>capSum c sites) || decide (need≤bill) || sites.any fun j=>
    decide (need+discount c p (p j) sites≤bill+q*p j)

/-- Branch only on saturation. The marked last site is allowed to be partial. -/
def search (a : I→I→ℕ) (c : I→ℕ) (pivot : I) (need : ℕ) (p : I→ℕ) (bill q : ℕ) :
    List I → Bool
  | []=>decide (c pivot<q ∨ need≤bill+p pivot*q)
  | j::rest=>
    if stopTest c p need bill q (j::(rest++[pivot])) then true else
      search a c pivot need p bill q rest &&
      (decide (q<c j) || search a c pivot need (fun i=>p i+a j i*c j) (bill+p j*c j) (q-c j) rest)

theorem stopped {a : I→I→ℕ} {c p : I→ℕ} {need bill q : ℕ} {f : I→ℝ} {l : List I}
    (box : ∀ i,0≤f i∧f i≤c i) (quota : total f l=q) (test : stopTest c p need bill q l=true) :
    (need:ℝ)≤bill+linear (fun i=>(p i:ℝ)) f l+pairs a f l := by
  simp only [stopTest,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at test
  obtain (excess|done)|⟨j,_,buy⟩:=test
  · have h:=within_capacity c f (fun i=>(box i).2) l
    rw [quota] at h
    exact False.elim (excess.not_ge (by exact_mod_cast h))
  · have h : (need:ℝ)≤bill:=by exact_mod_cast done
    linarith only [h,linear_pos (fun i=>(p i:ℝ)) f (by intro i;positivity) (fun i=>(box i).1) l,pairs_pos a f (fun i=>(box i).1) l]
  · have h : (need:ℝ)+(discount c p (p j) l:ℝ)≤bill+(q:ℝ)*p j:=by exact_mod_cast buy
    have low:=purchase c p f box (p j) l
    rw [quota] at low
    linarith only [h,low,pairs_pos a f (fun i=>(box i).1) l]

theorem search_sound {a : I→I→ℕ} {c : I→ℕ} {pivot : I} {need : ℕ} {f : I→ℝ}
    (box : ∀ i,0≤f i∧f i≤c i) (l : List I) (p : I→ℕ) (bill q : ℕ)
    (ends : ∀ i∈l,f i=0 ∨ f i=c i) (quota : total f (l++[pivot])=q)
    (ok : search a c pivot need p bill q l=true) :
    (need:ℝ)≤bill+linear (fun i=>(p i:ℝ)) f (l++[pivot])+pairs a f (l++[pivot]) := by
  induction l generalizing p bill q with
  | nil=>
    simp only [List.nil_append,total_cons,total_nil,add_zero] at quota
    simp only [search,decide_eq_true_eq] at ok
    rcases ok with excess|done
    · have h:= (box pivot).2
      rw [quota] at h
      exact False.elim (excess.not_ge (by exact_mod_cast h))
    · simp [pairs,quota];exact_mod_cast done
  | cons j l ih=>
    change total f (j::(l++[pivot]))=q at quota
    change (need:ℝ)≤bill+linear _ f (j::(l++[pivot]))+pairs a f (j::(l++[pivot]))
    by_cases stop:stopTest c p need bill q (j::(l++[pivot]))=true
    · exact stopped box quota stop
    simp only [search,stop,Bool.false_eq_true,if_false,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    have rest : ∀ i∈l,f i=0 ∨ f i=c i := fun i h=>ends i (List.mem_cons_of_mem _ h)
    rcases ends j (by simp) with zero|full
    · simp only [total_cons,zero,zero_add] at quota
      simpa only [linear_cons,pairs,zero,mul_zero,zero_mul,zero_add] using ih p bill q rest quota ok.1
    · have hn : 0≤total f (l++[pivot]) := List.sum_nonneg (fun x hx=>by obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx;exact (box i).1)
      simp only [total_cons,full] at quota
      have fits : c j≤q := by exact_mod_cast (show (c j:ℝ)≤q by linarith)
      have quota' : total f (l++[pivot])=((q-c j:ℕ):ℝ) := by rw [Nat.cast_sub fits];linarith
      have bound:=ih (fun i=>p i+a j i*c j) (bill+p j*c j) (q-c j) rest quota' (ok.2.resolve_left (not_lt.mpr fits))
      push_cast at bound
      rw [linear_add] at bound
      have same : (fun i=>(a j i:ℝ)*(c j:ℝ))=(fun i=>(c j:ℝ)*(a j i:ℝ)) := funext (fun _=>mul_comm _ _)
      rw [same,linear_scale] at bound
      simp only [linear_cons,pairs,full]
      linarith only [bound]

end SparseHalfSuite.ControlExtrema
#print axioms SparseHalfSuite.ControlExtrema.stopped
#print axioms SparseHalfSuite.ControlExtrema.search_sound
