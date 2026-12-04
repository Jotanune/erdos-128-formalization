import Main_FlagMassCell
namespace SparseHalfSuite.FlagMass
set_option maxHeartbeats 900000 in
theorem mass_guard_2 (m : ℝ) (low : 0≤m) (high : m≤1/2) :
    massGuard (14/25) (63/10) (7/10) m := by
  by_cases h0 : m≤1/4
  · apply mass_cell (l:=0) (h:=1/4) (by norm_num) low h0
    · intro i;fin_cases i <;> norm_num [cubic]
    · intro i;fin_cases i <;> norm_num [quartic]
  · by_cases h1 : m≤3/8
    · apply mass_cell (l:=1/4) (h:=3/8) (by norm_num) (le_of_not_ge h0) h1
      · intro i;fin_cases i <;> norm_num [cubic]
      · intro i;fin_cases i <;> norm_num [quartic]
    · by_cases h2 : m≤7/16
      · by_cases h3 : m≤13/32
        · apply mass_cell (l:=3/8) (h:=13/32) (by norm_num) (le_of_not_ge h1) h3
          · intro i;fin_cases i <;> norm_num [cubic]
          · intro i;fin_cases i <;> norm_num [quartic]
        · apply mass_cell (l:=13/32) (h:=7/16) (by norm_num) (le_of_not_ge h3) h2
          · intro i;fin_cases i <;> norm_num [cubic]
          · intro i;fin_cases i <;> norm_num [quartic]
      · by_cases h3 : m≤15/32
        · by_cases h4 : m≤29/64
          · apply mass_cell (l:=7/16) (h:=29/64) (by norm_num) (le_of_not_ge h2) h4
            · intro i;fin_cases i <;> norm_num [cubic]
            · intro i;fin_cases i <;> norm_num [quartic]
          · by_cases h5 : m≤59/128
            · apply mass_cell (l:=29/64) (h:=59/128) (by norm_num) (le_of_not_ge h4) h5
              · intro i;fin_cases i <;> norm_num [cubic]
              · intro i;fin_cases i <;> norm_num [quartic]
            · apply mass_cell (l:=59/128) (h:=15/32) (by norm_num) (le_of_not_ge h5) h3
              · intro i;fin_cases i <;> norm_num [cubic]
              · intro i;fin_cases i <;> norm_num [quartic]
        · apply mass_cell (l:=15/32) (h:=1/2) (by norm_num) (le_of_not_ge h3) high
          · intro i;fin_cases i <;> norm_num [cubic]
          · intro i;fin_cases i <;> norm_num [quartic]
end SparseHalfSuite.FlagMass
#print axioms SparseHalfSuite.FlagMass.mass_guard_2
