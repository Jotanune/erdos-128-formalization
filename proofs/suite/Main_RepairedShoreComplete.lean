import Main_RepairedShoreTable
import Main_RepairedShoreReal
open Finset
namespace SparseHalfSuite.RepairedPhysical
noncomputable section

theorem levels_distinct : Function.Injective level := by
  intro k l e
  apply le_antisymm
  · obtain ⟨i,r⟩:=rank_table.2.2.2 k
    have mem : i∈level k:=by simp [level,r]
    rw [e] at mem;simpa [level,r] using mem
  · obtain ⟨i,r⟩:=rank_table.2.2.2 l
    have mem : i∈level l:=by simp [level,r]
    rw [←e] at mem;simpa [level,r] using mem

theorem realized_levels {x : Site→ℝ} (box : Boxed x) (twins : x 16=x 17) (k : Fin 17) :
    ∃ t,0≤t ∧ shoreSet x t=level k := by
  obtain ⟨i,h⟩:=rank_table.2.2.2 k
  exact ⟨|x i|,abs_nonneg _,(level_at box twins i).trans (congrArg level h)⟩

theorem level_minima {x : Site→ℝ} (box : Boxed x) (twins : x 16=x 17)
    (t : ℝ) (b : Bool) (m : ℝ)
    (ok : admissible (shoreSet x t) (signedSet x (shoreSet x t) b)) :
    4484721/164738000≤oldBill (shoreSet x t) (signedSet x (shoreSet x t) b) ∧
    4306971/164738000≤halfBill (shoreSet x t) (signedSet x (shoreSet x t) b) m := by
  obtain ⟨k,eq⟩:=every_level box twins t ok.1
  rw [eq,sign_matches box k b] at ok ⊢
  obtain ⟨med,test⟩:=all_prices k
  obtain ⟨lo,hi⟩:=test b ok
  have full : (oldFloor:ℝ)≤oldBill (level k) (coloredLevel k b) :=by unfold oldBill;exact_mod_cast lo
  have h : (correctedFloor:ℝ)≤((baseCost (level k) (coloredLevel k b)+crossing (level k) (coloredLevel k b)/2:ℚ):ℝ)+(spreadQ k:ℝ)/4 := by exact_mod_cast hi
  have tight:=median_minimizes k med m
  constructor
  · simpa only [oldFloor,Rat.cast_div,Rat.cast_ofNat] using full
  · change _≤((baseCost _ _+crossing _ _/2:ℚ):ℝ)+spread (level k) m/4
    have hh:=h.trans (add_le_add_left (div_le_div_of_nonneg_right tight (by norm_num: (0:ℝ)≤4)) _)
    simpa only [correctedFloor,Rat.cast_div,Rat.cast_ofNat] using hh

theorem at_winning_level {x : Site→ℝ} (box : Boxed x) (twins : x 16=x 17) :
    let S:=shoreSet x |x 5|
    let B:=signedSet x S false
    S={5,6,16,17} ∧ B={16,17} ∧ admissible S B ∧ spread S (78/287)/2=3385/329476 ∧
    oldBill S B=4484721/164738000 ∧ halfBill S B (78/287)=4306971/164738000 ∧
    repairedBill S B (78/287)=4306971/164738000 := by
  obtain ⟨rank,ss,bb,ok,median,spread0,old,half⟩:=attained_table
  dsimp only
  rw [level_at box twins 5,rank,sign_matches box]
  have sp : spread (level 2) (78/287:ℝ)=(spreadQ 2:ℝ) := by
    have m:(medianQ 2:ℝ)=(78/287:ℝ):=by simpa only [Rat.cast_div,Rat.cast_ofNat] using congrArg (fun q:ℚ=>(q:ℝ)) median
    rw [←m,spread_at_median]
  have o:oldBill (level 2) (coloredLevel 2 false)=4484721/164738000 := by
    unfold oldBill;rw [old];norm_num [oldFloor]
  have p:halfBill (level 2) (coloredLevel 2 false) (78/287)=4306971/164738000 := by
    unfold halfBill;rw [sp];have eq:=congrArg (fun q:ℚ=>(q:ℝ)) half
    push_cast at eq
    simpa [correctedFloor] using eq
  refine ⟨ss,bb,ok,?_,o,p,?_⟩
  · rw [sp];simpa only [Rat.cast_div,Rat.cast_ofNat] using congrArg (fun q:ℚ=>(q:ℝ)) spread0
  · rw [repairedBill,o,p];norm_num

theorem shore_minima {x : Site→ℝ} (box : Boxed x) (twins : x 16=x 17) :
    IsLeast {q : ℝ | ∃ (t : ℝ) (b : Bool) (m : ℝ),
      admissible (shoreSet x t) (signedSet x (shoreSet x t) b) ∧
      q=repairedBill (shoreSet x t) (signedSet x (shoreSet x t) b) m} (4306971/164738000) ∧
    IsLeast {q : ℝ | ∃ (t : ℝ) (b : Bool),
      admissible (shoreSet x t) (signedSet x (shoreSet x t) b) ∧
      q=oldBill (shoreSet x t) (signedSet x (shoreSet x t) b)} (4484721/164738000) := by
  obtain ⟨_,_,ok,_,o,_,p⟩:=at_winning_level box twins
  constructor
  · refine ⟨⟨|x 5|,false,78/287,ok,p.symm⟩,?_⟩
    rintro q ⟨t,b,m,yes,rfl⟩
    obtain ⟨h,j⟩:=level_minima box twins t b m yes
    exact le_min (le_trans (by norm_num : (4306971/164738000:ℝ)≤4484721/164738000) h) j
  · refine ⟨⟨|x 5|,false,ok,o.symm⟩,?_⟩
    rintro q ⟨t,b,yes,rfl⟩;exact (level_minima box twins t b 0 yes).1

end
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.levels_distinct
#print axioms SparseHalfSuite.RepairedPhysical.realized_levels
#print axioms SparseHalfSuite.RepairedPhysical.level_minima
#print axioms SparseHalfSuite.RepairedPhysical.at_winning_level
#print axioms SparseHalfSuite.RepairedPhysical.shore_minima
