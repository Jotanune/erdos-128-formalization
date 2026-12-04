from pathlib import Path
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[k]='1'
h=Path(__file__).resolve().parent
src=h.parents[2]/'arxiv_suite_v2/lean_suite'
def get(n):return (src/(n+'.lean')).read_text(encoding='utf-8')
def out(n,s):(h/(n+'.lean')).write_text(s,encoding='utf-8')
# Link to physical finite graph lemmas using their original theorem names.
text=get('Main_CompletionEnvelope')
p=text[text.index('theorem high_degree'):text.index('\nend\nend SparseHalfSuite.Completion')]
p=p[:p.index('  let S :=')]+p[p.index('  let family :='):]
p=p.replace('theorem high_degree','theorem large_independent_at_489').replace('{v : I} (high : 919/2500≤row (matrixOf E) w v)','{S : Finset I} (indS : Independent E S) (high : 919/2500≤value w S)').replace('trace_independent sy tf _ _','indS').replace('high.trans (val ▸ maximal S mem)','high.trans (maximal S mem)')
out('IndCap489','''import Main_DiscreteCompletion
import Main_ForestDensity
open Finset R3Spectral
namespace SparseHalfSuite.Completion
open Cuts Minimum PathStructure DegreeReduction FiniteRows TraceCut
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}
'''+p+'''
theorem bad_independent_cap (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (bad : 489/20000≤beta (matrixOf E) w) (S : Finset I) (ind : Independent E S) :
    value w S<919/2500 := by
  by_contra! h
  have cheap := large_independent_at_489 sy ir tf hw discrete_completion_proved ind h
  linarith only [bad,cheap]

theorem bad_density_upper (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (external : DensityCut (Set.Ioi (3197/10000)) (1/25))
    (bad : 489/20000≤beta (matrixOf E) w) : 2*energy (matrixOf E) w≤3197/10000 := by
  exact le_of_not_gt (forest_density_band E sy ir tf hw discrete_completion_proved isOpen_Ioi external (by linarith only [bad]))

end SparseHalfSuite.Completion
#print axioms SparseHalfSuite.Completion.bad_independent_cap
#print axioms SparseHalfSuite.Completion.bad_density_upper
''')
text=get('Main_SmallCutMoment').replace('pure_shore_price','b03_pure_price').replace('3/125','489/20000').replace('12/125','489/5000').replace('203/2000','83/800')
out('B03Moment',text)
p=get('Main_SmallCutPhysical')
p=p[:p.index('  have short :')]
p=p.replace('import Main_SmallCutMoment','import B03Moment').replace('small_cut_stability','b03_physical').replace('401/10000','411/10000').replace('pure_shore_price','b03_pure_price').replace('203/2000','83/800')
p=p.replace('beta (matrixOf E) w≤3/125+(43/100)*max 0 (insideCost (matrixOf E) w S-1/25) := by','beta (matrixOf E) w<489/20000 := by')
a=p.index('  change 3/125+');b=p.index('  have upper :')
p=p[:a]+'''  have bad : 489/20000≤beta A w := violation
'''+p[b:]
p=p.replace('my big.le bad.le','my big.le bad').replace('4*(3/125)','4*(489/20000)').replace('(T:=b) bad.le','(T:=b) bad')
p=p.replace('  have jcap := small_cut_density (x:=x) (j:=j) (by linarith) (by linarith)','''  have jcap : j≤(83/800)*(1-x)^2 := by
    by_cases left : x≤37/100
    · nlinarith only [cut,u0,mul_nonneg (sub_nonneg.mpr left) (show 0≤1-x+63/100 by linarith)]
    by_cases mid : x≤3/8
    · rw [cutEnvelope,if_pos mid,Completion.lowerEnvelope] at restore
      nlinarith only [restore,bad,cut,le_of_not_ge left,mid,mul_nonneg (show 0≤x-37/100 by linarith) (sub_nonneg.mpr mid)]
    · rw [cutEnvelope,if_neg mid] at restore
      nlinarith only [restore,bad,cut,sq_nonneg (x-183/483)]''')
p+='''  have mult := mul_le_mul_of_nonneg_left cap xx.le
  change x*i≤x*(411/10000) at mult
  by_cases mid : x≤3/8
  · rw [cutEnvelope,if_pos mid,Completion.lowerEnvelope] at cubic
    have slack := mul_nonneg (mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr mid))
      (show 0≤3/2*(x+1/3+3/8)-5/4 by linarith)
    change 489/20000≤b at bad
    nlinarith only [mid,lower,mult,cubic,bad,slack]
  · rw [cutEnvelope,if_neg mid] at cubic
    have slack := mul_nonneg (show 0≤x-3/8 by linarith) (sq_nonneg (x-2/5))
    change 489/20000≤b at bad
    nlinarith only [mult,cubic,bad,slack,sq_nonneg (x-2711/6750)]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.b03_physical
'''
out('B03Physical',p)


