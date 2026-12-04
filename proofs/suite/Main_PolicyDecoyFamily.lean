import Main_PolicySeparated000
import Main_PolicySeparated001
import Main_PolicySeparated010
import Main_PolicySeparated011
import Main_PolicySeparated100
import Main_PolicySeparated101
import Main_PolicySeparated110
import Main_PolicySeparated111
import Main_PolicySeparated200
import Main_PolicySeparated201
import Main_PolicySeparated210
import Main_PolicySeparated211
import Main_PolicySeparated300
import Main_PolicySeparated301
import Main_PolicySeparated310
import Main_PolicySeparated311
import Main_PolicySeparated400
import Main_PolicySeparated401
import Main_PolicySeparated410
import Main_PolicySeparated411
import Main_PolicySeparated500
import Main_PolicySeparated501
import Main_PolicySeparated510
import Main_PolicySeparated511
open SpectralReplay Finset R4Six
namespace SparseHalfSuite.ReplayBounds
noncomputable section
def separatedGraph : Fin 6 → R2Replay.Data:=![g0,g1,g2,g3,g4,g5]
def detachedMass : Fin 6 → ℝ:=![1/500,1/200,1/100,1/500,1/200,1/100]
def normalCorePrice (i : Fin 6) (corrected : Bool) : ℝ:=
  if i.val<3 then (if corrected then 25381/1240020 else 42143/2066700)
  else (if corrected then 2599/143641 else 5749/287282)
def separatedSchedule (i : Fin 6) (p corrected : Bool) : List Proposal:=
  if corrected then (if p then ![ps001,ps101,ps201,ps301,ps401,ps501] i else ![ps000,ps100,ps200,ps300,ps400,ps500] i)
  else (if p then ![ps011,ps111,ps211,ps311,ps411,ps511] i else ![ps010,ps110,ps210,ps310,ps410,ps510] i)

theorem detached_masses (i : Fin 6) :
    vertexWeight (separatedGraph i).graph 11+vertexWeight (separatedGraph i).graph 12=detachedMass i := by
  fin_cases i <;> norm_num [separatedGraph,detachedMass,vertexWeight,g0,g1,g2,g3,g4,g5]

theorem separated_terminal_costs (i : Fin 6) (p corrected : Bool) :
    DecoyCost (separatedGraph i) p corrected (separatedSchedule i p corrected) ((1-detachedMass i)^2*normalCorePrice i corrected) := by
  fin_cases i <;> cases p <;> cases corrected
  · change DecoyCost g0 false false ps010 ((1-(1/500:ℝ))^2*(42143/2066700))
    rw [show (1-(1/500:ℝ))^2*(42143/2066700)=10493649143/516675000000 by norm_num]
    exact Separated010.physical_cost
  · change DecoyCost g0 false true ps000 ((1-(1/500:ℝ))^2*(25381/1240020))
    rw [show (1-(1/500:ℝ))^2*(25381/1240020)=6319894381/310005000000 by norm_num]
    exact Separated000.physical_cost
  · change DecoyCost g0 true false ps011 ((1-(1/500:ℝ))^2*(42143/2066700))
    rw [show (1-(1/500:ℝ))^2*(42143/2066700)=10493649143/516675000000 by norm_num]
    exact Separated011.physical_cost
  · change DecoyCost g0 true true ps001 ((1-(1/500:ℝ))^2*(25381/1240020))
    rw [show (1-(1/500:ℝ))^2*(25381/1240020)=6319894381/310005000000 by norm_num]
    exact Separated001.physical_cost
  · change DecoyCost g1 false false ps110 ((1-(1/200:ℝ))^2*(42143/2066700))
    rw [show (1-(1/200:ℝ))^2*(42143/2066700)=1668904943/82668000000 by norm_num]
    exact Separated110.physical_cost
  · change DecoyCost g1 false true ps100 ((1-(1/200:ℝ))^2*(25381/1240020))
    rw [show (1-(1/200:ℝ))^2*(25381/1240020)=1005112981/49600800000 by norm_num]
    exact Separated100.physical_cost
  · change DecoyCost g1 true false ps111 ((1-(1/200:ℝ))^2*(42143/2066700))
    rw [show (1-(1/200:ℝ))^2*(42143/2066700)=1668904943/82668000000 by norm_num]
    exact Separated111.physical_cost
  · change DecoyCost g1 true true ps101 ((1-(1/200:ℝ))^2*(25381/1240020))
    rw [show (1-(1/200:ℝ))^2*(25381/1240020)=1005112981/49600800000 by norm_num]
    exact Separated101.physical_cost
  · change DecoyCost g2 false false ps210 ((1-(1/100:ℝ))^2*(42143/2066700))
    rw [show (1-(1/100:ℝ))^2*(42143/2066700)=137681181/6889000000 by norm_num]
    exact Separated210.physical_cost
  · change DecoyCost g2 false true ps200 ((1-(1/100:ℝ))^2*(25381/1240020))
    rw [show (1-(1/100:ℝ))^2*(25381/1240020)=27639909/1377800000 by norm_num]
    exact Separated200.physical_cost
  · change DecoyCost g2 true false ps211 ((1-(1/100:ℝ))^2*(42143/2066700))
    rw [show (1-(1/100:ℝ))^2*(42143/2066700)=137681181/6889000000 by norm_num]
    exact Separated211.physical_cost
  · change DecoyCost g2 true true ps201 ((1-(1/100:ℝ))^2*(25381/1240020))
    rw [show (1-(1/100:ℝ))^2*(25381/1240020)=27639909/1377800000 by norm_num]
    exact Separated201.physical_cost
  · change DecoyCost g3 false false ps310 ((1-(1/500:ℝ))^2*(5749/287282))
    rw [show (1-(1/500:ℝ))^2*(5749/287282)=1431506749/71820500000 by norm_num]
    exact Separated310.physical_cost
  · change DecoyCost g3 false true ps300 ((1-(1/500:ℝ))^2*(2599/143641))
    rw [show (1-(1/500:ℝ))^2*(2599/143641)=647153599/35910250000 by norm_num]
    exact Separated300.physical_cost
  · change DecoyCost g3 true false ps311 ((1-(1/500:ℝ))^2*(5749/287282))
    rw [show (1-(1/500:ℝ))^2*(5749/287282)=1431506749/71820500000 by norm_num]
    exact Separated311.physical_cost
  · change DecoyCost g3 true true ps301 ((1-(1/500:ℝ))^2*(2599/143641))
    rw [show (1-(1/500:ℝ))^2*(2599/143641)=647153599/35910250000 by norm_num]
    exact Separated301.physical_cost
  · change DecoyCost g4 false false ps410 ((1-(1/200:ℝ))^2*(5749/287282))
    rw [show (1-(1/200:ℝ))^2*(5749/287282)=227666149/11491280000 by norm_num]
    exact Separated410.physical_cost
  · change DecoyCost g4 false true ps400 ((1-(1/200:ℝ))^2*(2599/143641))
    rw [show (1-(1/200:ℝ))^2*(2599/143641)=102922999/5745640000 by norm_num]
    exact Separated400.physical_cost
  · change DecoyCost g4 true false ps411 ((1-(1/200:ℝ))^2*(5749/287282))
    rw [show (1-(1/200:ℝ))^2*(5749/287282)=227666149/11491280000 by norm_num]
    exact Separated411.physical_cost
  · change DecoyCost g4 true true ps401 ((1-(1/200:ℝ))^2*(2599/143641))
    rw [show (1-(1/200:ℝ))^2*(2599/143641)=102922999/5745640000 by norm_num]
    exact Separated401.physical_cost
  · change DecoyCost g5 false false ps510 ((1-(1/100:ℝ))^2*(5749/287282))
    rw [show (1-(1/100:ℝ))^2*(5749/287282)=56345949/2872820000 by norm_num]
    exact Separated510.physical_cost
  · change DecoyCost g5 false true ps500 ((1-(1/100:ℝ))^2*(2599/143641))
    rw [show (1-(1/100:ℝ))^2*(2599/143641)=25472799/1436410000 by norm_num]
    exact Separated500.physical_cost
  · change DecoyCost g5 true false ps511 ((1-(1/100:ℝ))^2*(5749/287282))
    rw [show (1-(1/100:ℝ))^2*(5749/287282)=56345949/2872820000 by norm_num]
    exact Separated511.physical_cost
  · change DecoyCost g5 true true ps501 ((1-(1/100:ℝ))^2*(2599/143641))
    rw [show (1-(1/100:ℝ))^2*(2599/143641)=25472799/1436410000 by norm_num]
    exact Separated501.physical_cost
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.detached_masses
#print axioms SparseHalfSuite.ReplayBounds.separated_terminal_costs
