import Main_FlagMassCell
namespace SparseHalfSuite.FlagMass
set_option maxHeartbeats 900000 in
theorem mass_guard_0 (m : ℝ) (low : 0≤m) (high : m≤1/2) :
    massGuard (51/100) (189/4) (19/10) m := by
  by_cases h0 : m≤1/4
  · apply mass_cell (l:=0) (h:=1/4) (by norm_num) low h0
    · intro i;fin_cases i <;> norm_num [cubic]
    · intro i;fin_cases i <;> norm_num [quartic]
  · by_cases h1 : m≤3/8
    · apply mass_cell (l:=1/4) (h:=3/8) (by norm_num) (le_of_not_ge h0) h1
      · intro i;fin_cases i <;> norm_num [cubic]
      · intro i;fin_cases i <;> norm_num [quartic]
    · by_cases h2 : m≤7/16
      · apply mass_cell (l:=3/8) (h:=7/16) (by norm_num) (le_of_not_ge h1) h2
        · intro i;fin_cases i <;> norm_num [cubic]
        · intro i;fin_cases i <;> norm_num [quartic]
      · by_cases h3 : m≤15/32
        · apply mass_cell (l:=7/16) (h:=15/32) (by norm_num) (le_of_not_ge h2) h3
          · intro i;fin_cases i <;> norm_num [cubic]
          · intro i;fin_cases i <;> norm_num [quartic]
        · by_cases h4 : m≤31/64
          · apply mass_cell (l:=15/32) (h:=31/64) (by norm_num) (le_of_not_ge h3) h4
            · intro i;fin_cases i <;> norm_num [cubic]
            · intro i;fin_cases i <;> norm_num [quartic]
          · by_cases h5 : m≤63/128
            · by_cases h6 : m≤125/256
              · apply mass_cell (l:=31/64) (h:=125/256) (by norm_num) (le_of_not_ge h4) h6
                · intro i;fin_cases i <;> norm_num [cubic]
                · intro i;fin_cases i <;> norm_num [quartic]
              · by_cases h7 : m≤251/512
                · apply mass_cell (l:=125/256) (h:=251/512) (by norm_num) (le_of_not_ge h6) h7
                  · intro i;fin_cases i <;> norm_num [cubic]
                  · intro i;fin_cases i <;> norm_num [quartic]
                · by_cases h8 : m≤503/1024
                  · apply mass_cell (l:=251/512) (h:=503/1024) (by norm_num) (le_of_not_ge h7) h8
                    · intro i;fin_cases i <;> norm_num [cubic]
                    · intro i;fin_cases i <;> norm_num [quartic]
                  · apply mass_cell (l:=503/1024) (h:=63/128) (by norm_num) (le_of_not_ge h8) h5
                    · intro i;fin_cases i <;> norm_num [cubic]
                    · intro i;fin_cases i <;> norm_num [quartic]
            · apply mass_cell (l:=63/128) (h:=1/2) (by norm_num) (le_of_not_ge h5) high
              · intro i;fin_cases i <;> norm_num [cubic]
              · intro i;fin_cases i <;> norm_num [quartic]
end SparseHalfSuite.FlagMass
#print axioms SparseHalfSuite.FlagMass.mass_guard_0
