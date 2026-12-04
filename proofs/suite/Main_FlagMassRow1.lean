import Main_FlagMassCell
namespace SparseHalfSuite.FlagMass
set_option maxHeartbeats 900000 in
theorem mass_guard_1 (m : ℝ) (low : 0≤m) (high : m≤1/2) :
    massGuard (53/100) (57/4) (23/20) m := by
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
          · by_cases h5 : m≤61/128
            · apply mass_cell (l:=15/32) (h:=61/128) (by norm_num) (le_of_not_ge h3) h5
              · intro i;fin_cases i <;> norm_num [cubic]
              · intro i;fin_cases i <;> norm_num [quartic]
            · by_cases h6 : m≤123/256
              · by_cases h7 : m≤245/512
                · by_cases h8 : m≤489/1024
                  · by_cases h9 : m≤977/2048
                    · apply mass_cell (l:=61/128) (h:=977/2048) (by norm_num) (le_of_not_ge h5) h9
                      · intro i;fin_cases i <;> norm_num [cubic]
                      · intro i;fin_cases i <;> norm_num [quartic]
                    · apply mass_cell (l:=977/2048) (h:=489/1024) (by norm_num) (le_of_not_ge h9) h8
                      · intro i;fin_cases i <;> norm_num [cubic]
                      · intro i;fin_cases i <;> norm_num [quartic]
                  · apply mass_cell (l:=489/1024) (h:=245/512) (by norm_num) (le_of_not_ge h8) h7
                    · intro i;fin_cases i <;> norm_num [cubic]
                    · intro i;fin_cases i <;> norm_num [quartic]
                · apply mass_cell (l:=245/512) (h:=123/256) (by norm_num) (le_of_not_ge h7) h6
                  · intro i;fin_cases i <;> norm_num [cubic]
                  · intro i;fin_cases i <;> norm_num [quartic]
              · apply mass_cell (l:=123/256) (h:=31/64) (by norm_num) (le_of_not_ge h6) h4
                · intro i;fin_cases i <;> norm_num [cubic]
                · intro i;fin_cases i <;> norm_num [quartic]
          · apply mass_cell (l:=31/64) (h:=1/2) (by norm_num) (le_of_not_ge h4) high
            · intro i;fin_cases i <;> norm_num [cubic]
            · intro i;fin_cases i <;> norm_num [quartic]
end SparseHalfSuite.FlagMass
#print axioms SparseHalfSuite.FlagMass.mass_guard_1
