import PowerGap.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace PowerGap
open Real

/-- Uniform four-point estimate over the rationals. No powerfulness premise.
This is the explicit input still to be derived from Sharp Mordell. -/
def HeightInput : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ x y z : ℕ, 0 < x → x < y → y < z →
    log y + log z - log (G x y z) ≤ (1+δ)*log (R x y z) + B

theorem log_budget {x y z : ℕ} (hx : 0 < x) (h : x < y) (k : y < z)
    (px : Powerful x) (py : Powerful y) (pz : Powerful z) :
    2*log (G x y z) + 2*log (R x y z) ≤
      log x + log y + log z + 2*log (Q x y z) := by
  have hy := lt_trans hx h
  have hz := lt_trans hy k
  have hg := g_pos (z := z) hx hy
  have hr : 0 < R x y z := rad_pos _
  have hq := q_pos h k
  have hh := Nat.le_of_dvd (by positivity) (radical_budget hx h k px py pz)
  have hu := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hh)
  push_cast at hu
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow] at hu
  norm_num at hu
  exact hu

theorem log_lcm (H : HeightInput) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y z : ℕ, 0 < x → x < y → y < z →
      Powerful x → Powerful y → Powerful z →
      (1/2 - ε)*log x ≤ log (Q x y z) + B := by
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := lt_min (by linarith) (by norm_num)
  have d1 : δ ≤ ε/2 := min_le_left _ _
  have d2 : δ ≤ 1/2 := min_le_right _ _
  obtain ⟨B,hB,hbound⟩ := H δ hd
  refine ⟨B,hB,?_⟩
  intro x y z hx h k px py pz
  have hy := lt_trans hx h
  have hg := g_pos (z := z) hx hy
  have hr : 0 < R x y z := rad_pos _
  have h1 := hbound x y z hx h k
  have h2 := log_budget hx h k px py pz
  have h3 := Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).mpr h.le)
  have h4 := Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).mpr k.le)
  have h5 := Real.log_nonneg (x := (x : ℝ)) (by exact_mod_cast hx)
  have h6 := Real.log_nonneg (x := (G x y z : ℝ)) (by exact_mod_cast hg)
  have h7 := Real.log_nonneg (x := (R x y z : ℝ)) (by exact_mod_cast hr)
  have aux : (1-δ)*(log y + log z - log (G x y z)) ≤ log (R x y z) + B := by
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-δ by linarith),
      mul_nonneg (sq_nonneg δ) h7, mul_nonneg hd.le hB]
  linarith [mul_nonneg (show 0 ≤ 1/2 - δ by linarith)
      (show 0 ≤ log y + log z - 2*log x by linarith),
    mul_nonneg hd.le h6, mul_nonneg (show 0 ≤ ε-2*δ by linarith) h5]

theorem lcm_bound (H : HeightInput) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y z : ℕ, 0 < x → x < y → y < z →
      Powerful x → Powerful y → Powerful z →
      C * (x : ℝ) ^ (1/2 - ε) ≤ (Q x y z : ℝ) := by
  obtain ⟨B,_,hb⟩ := log_lcm H ε he
  refine ⟨exp (-B), exp_pos _, ?_⟩
  intro x y z hx h k px py pz
  have hq := q_pos h k
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_exp, log_rpow (by positivity)]
  linarith [hb x y z hx h k px py pz]

theorem q_cube {x y z : ℕ} (h : x < y) (k : y < z) : Q x y z ≤ (z-x)^3 := by
  have hu := Nat.le_of_dvd (show 0 < (y-x)*(z-y)*(z-x) by
    exact Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt h) (Nat.sub_pos_of_lt k))
      (Nat.sub_pos_of_lt (lt_trans h k))) ((Nat.lcm_dvd_mul (Nat.lcm (y-x) (z-y)) (z-x)).trans
        (Nat.mul_dvd_mul_right (Nat.lcm_dvd_mul _ _) _))
  rw [pow_succ, sq]
  exact hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))

theorem diameter (H : HeightInput) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y z : ℕ, 0 < x → x < y → y < z →
      Powerful x → Powerful y → Powerful z →
      C * (x : ℝ) ^ (1/6 - ε) ≤ ((z-x : ℕ) : ℝ) := by
  obtain ⟨B,_,hb⟩ := log_lcm H (3*ε) (by positivity)
  refine ⟨exp (-B/3), exp_pos _, ?_⟩
  intro x y z hx h k px py pz
  have ht := Nat.sub_pos_of_lt (lt_trans h k)
  have hq := q_pos h k
  have hu := Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).mpr (q_cube h k))
  rw [Nat.cast_pow, log_pow] at hu
  norm_num at hu
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_exp, log_rpow (by positivity)]
  linarith [hb x y z hx h k px py pz]

end PowerGap
