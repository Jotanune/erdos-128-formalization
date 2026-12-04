import Main_IntervalProducts
import R4_RepairedCheck
open SpectralReplay
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem magnitude {a : Box} {x : ℝ} (p : Encloses a x) : |x| * scale≤(a.mag:ℝ) := by
  have sp := scale_pos
  rw [←show |x*scale|=|x| * scale by rw [abs_mul,abs_of_pos sp]]
  change |x*scale|≤((max (-a.lo) a.hi:ℤ):ℝ)
  rw [Int.cast_max,Int.cast_neg,abs_le]
  exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith only [p.1]),p.2.trans (le_max_right _ _)⟩

theorem absolute {a : Box} {x : ℝ} (p : Encloses a x) : Encloses (R4.absB a) |x| := by
  refine ⟨?_,magnitude p⟩
  change ((max 0 (max a.lo (-a.hi)):ℤ):ℝ)≤_
  simp only [Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
  have sp := scale_pos
  have lo := mul_le_mul_of_nonneg_right (le_abs_self x) sp.le
  have hi := mul_le_mul_of_nonneg_right (neg_le_abs x) sp.le
  rw [neg_mul] at hi
  exact ⟨mul_nonneg (abs_nonneg _) sp.le,p.1.trans lo,(neg_le_neg p.2).trans hi⟩

theorem clip {a : Box} {x : ℝ} (p : Encloses a x) : Encloses (R4.clipB a) (max (-1) (min 1 x)) := by
  have sp := scale_pos
  unfold Encloses R4.clipB
  simp only [Int.cast_max,Int.cast_min,Int.cast_neg,max_mul_of_nonneg _ _ sp.le,min_mul_of_nonneg _ _ sp.le,neg_one_mul,one_mul]
  exact ⟨max_le_max_left _ (min_le_min_left _ p.1),max_le_max_left _ (min_le_min_left _ p.2)⟩

theorem exclude_zero {a : Box} {x : ℝ} (p : Encloses a x) (h : a.avoidZero=true) : x≠0 := by
  have sides : a.hi<0 ∨ 0<a.lo := by simpa [Box.avoidZero] using h
  rintro rfl
  rcases sides with hi|lo
  · have := p.2;rw [zero_mul] at this;exact (not_le_of_gt (by exact_mod_cast hi)) this
  · have := p.1;rw [zero_mul] at this;exact (not_le_of_gt (by exact_mod_cast lo)) this

theorem list_accumulate {J : Type} (s : List J) (b : J→Box) (y : J→ℝ) (start : Box) (a : ℝ)
    (acc : Encloses start a) (items : ∀ i∈s,Encloses (b i) (y i)) :
    Encloses (s.foldl (fun u i=>u.add (b i)) start) (a+(s.map y).sum) := by
  induction s generalizing start a with
  | nil => simpa using acc
  | cons j s ih =>
    have next := sum acc (items j (by simp))
    have fin := ih (start.add (b j)) (a+y j) next (fun i hi=>items i (by simp [hi]))
    simpa [add_assoc] using fin

theorem make_coord (n i : ℕ) (g : ℕ→Box) (hi : i<n) : get (makeV n g) i=g i := by
  simp [SpectralReplay.get,makeV,hi]

theorem sum_made (n : ℕ) (b : ℕ→Box) (y : ℕ→ℝ) (items : ∀ i<n,Encloses (b i) (y i)) :
    Encloses (sumV (makeV n b)) (((List.range n).map y).sum) := by
  have truth := list_accumulate (List.range n) b y z 0 (by simpa [z] using whole 0) (fun i hi=>items i (List.mem_range.mp hi))
  simpa [sumV,makeV,List.foldl_map] using truth

theorem dot_bounds (a b : Vec) (x y : ℕ→ℝ)
    (xs : ∀ i<a.size,Encloses (get a i) (x i)) (ys : ∀ i<a.size,Encloses (get b i) (y i)) :
    Encloses (dots a b) (((List.range a.size).map (fun i=>x i*y i)).sum) :=
  sum_made _ _ _ (fun i hi=>product (xs i hi) (ys i hi))

end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.magnitude
#print axioms SparseHalfSuite.ReplayBounds.absolute
#print axioms SparseHalfSuite.ReplayBounds.clip
#print axioms SparseHalfSuite.ReplayBounds.exclude_zero
#print axioms SparseHalfSuite.ReplayBounds.list_accumulate
#print axioms SparseHalfSuite.ReplayBounds.make_coord
#print axioms SparseHalfSuite.ReplayBounds.sum_made
#print axioms SparseHalfSuite.ReplayBounds.dot_bounds
