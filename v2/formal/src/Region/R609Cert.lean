import Verify.Bernstein
import Mathlib.Tactic.FieldSimp

/-! R609, §5. Fixed signs on the full real intervals.
The three scaled polynomials are reconstructed from the analytic functions below. -/
noncomputable section
namespace L128.R609
open Bernstein
def t (y : ℝ) := 1 - 8*y + 12*y^2
def Q (y : ℝ) := -1 + 8*y - 8*y^2
def a (y : ℝ) := -5 + 28*y - 40*y^2
def a₀ : ℝ := 53/2350
def L : ℝ := 273/5875
def E (y : ℝ) := a y * Q y + 400 * a₀ * t y * y
def N (y : ℝ) := 5 * ((6*y/50-L)*(Q y)^2 +
    6/5 * a y * a₀*y*Q y + 240*t y*y^2*a₀^2)
def Z (y : ℝ) := 2000*t y*(6*y/50-L) - 3*(a y)^2

theorem E_neg {y : ℝ} (hl : 1/2 ≤ y) (hu : y ≤ 11/20) : E y < 0 := by
  have ht : 0 ≤ 20*y-10 := by linarith
  have hs : 20*y-10 ≤ 1 := by linarith
  apply neg_pos.mp
  apply certifyPos [1,4*869/940,6*969/1175,4*3263/4700,12333/23500]
    (by decide) (by norm_num [checkPos, check]) ht hs
  norm_num [eval, E, a, Q, a₀, t]
  ring

theorem N_nonneg {y : ℝ} (hl : 1/2 ≤ y) (hu : y ≤ 11/20) : 0 ≤ N y := by
  have ht : 0 ≤ 20*y-10 := by linarith
  have hs : 20*y-10 ≤ 1 := by linarith
  apply certify [0,5*3633/1380625,10*70593/13806250,10*1031913/138062500,
    5*5413047/552250000,1354803/110450000] (by norm_num [checkPos, check]) ht hs
  norm_num [eval, N, Q, t, a, L, a₀]
  ring

theorem Z_pos {y : ℝ} (hl : 11/20 ≤ y) (hu : y ≤ 16/25) : 0 < Z y := by
  have ht : 0 ≤ (100*y-55)/9 := by linarith
  have hs : (100*y-55)/9 ≤ 1 := by linarith
  apply certifyPos [1479/4700,4*14424/5875,6*156441/29375,4*2570673/293750,
    8990211/734375] (by decide) (by norm_num [checkPos, check]) ht hs
  norm_num [eval, Z, t, L, a]
  ring

def d (y : ℝ) := (y-1/2)/y
def T (y : ℝ) := 2*d y + (d y)^2
def A (y : ℝ) := y - 3/5 - y*T y
def H (y j : ℝ) := 6*y/50 + 6*A y*j + 60*T y*j^2
def J (y : ℝ) := 4*a₀*y^2 / Q y

theorem T_eq {y : ℝ} (hy : 0 < y) : T y = t y / (4*y^2) := by
  unfold T t d
  field_simp
  ring

theorem Q_eq {y : ℝ} (hy : 0 < y) : 1-T y = Q y / (4*y^2) := by
  rw [T_eq hy]
  unfold Q t
  field_simp
  ring

theorem A_eq {y : ℝ} (hy : 0 < y) : A y = a y / (20*y) := by
  unfold A a
  rw [T_eq hy]
  unfold t
  field_simp
  ring

theorem E_eq {y : ℝ} (hy : 0 < y) :
    E y = 80*y^3*(A y*(1-T y) + 20*T y*a₀) := by
  rw [A_eq hy, Q_eq hy, T_eq hy]
  unfold E
  field_simp
  ring

theorem N_eq {y : ℝ} (hy : 0 < y) (hq : 0 < Q y) :
    N y = 5*(Q y)^2*(H y (J y)-L) := by
  unfold H J N
  rw [A_eq hy, T_eq hy]
  field_simp
  ring

theorem Z_eq {y : ℝ} (hy : 0 < y) :
    Z y = 200*y^2*(40*T y*(6*y/50-L) - 6*(A y)^2) := by
  rw [A_eq hy, T_eq hy]
  unfold Z
  field_simp
  ring
end L128.R609
