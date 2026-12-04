from pathlib import Path
import os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[k]='1'
h=Path(__file__).resolve().parent;p=h/'CheapPhysicalMoment.lean';s=p.read_text(encoding='utf-8-sig')
s=s.replace('theorem near_cheap_site_law','''omit [Fintype I] [DecidableEq I] in
theorem max_shift_at_site {t m d e g : ℝ} (pos : 0<1+4*t)
    (pay : e≤m-4*t*(1-d)^2)
    (gap : m-4*t+(4*t+m)^2/(1+4*t)≤(2*m)^2-g) :
    e-d^2+2*m*d≤(2*m)^2-g := by
  have high := (div_le_iff₀ pos).mp (show (4*t+m)^2/(1+4*t)≤(2*m)^2-g-(m-4*t) by linarith only [gap])
  apply le_of_mul_le_mul_left (a:=1+4*t) _ pos
  nlinarith only [high,sq_nonneg ((1+4*t)*d-(m+4*t)),mul_le_mul_of_nonneg_left pay pos.le]

theorem near_cheap_site_law''').replace('omit [Fintype I] [DecidableEq I] in\n','')
s=s.replace('by dsimp [σ,q,p];field_simp [show y≠0 by linarith];ring','''by
    have once : 4*T*p^2=T/y^2 := by dsimp [p];field_simp [y0.ne'];ring
    dsimp only [σ];rw [once];field_simp [q0.ne'];ring''')
s=s.replace('rcases tf.entries i j with z|o <;> simp [z,o]','rcases tf.entries i j with z|z <;> simp [z]')
a=s.index('    have dgap');b=s.index('  · intro i h',a)
s=s[:a]+'''    exact max_shift_at_site pos pay gap
'''+s[b:]
s=s.replace('    change e i≤d i*((μ-4*T*p^2)/q) at pay','''    change e i≤d i*(μ-4*T*p^2)/q at pay
    rw [mul_div_assoc] at pay''')
p.write_text(s,encoding='utf-8')

