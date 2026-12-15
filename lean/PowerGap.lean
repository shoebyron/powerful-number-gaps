import PowerGap.Marks
import PowerGap.Refined
import PowerGap.Optimal
import PowerGap.Bounds
import PowerGap.Interface

namespace PowerGap
open Real

theorem infinitely_many : (Set.ofPred Powerful).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  refine ⟨(n+1)^2, ?_, by nlinarith⟩
  intro p hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow dv) 2

/-- The polynomial-gap target under the stated rational height input.
Here Powerful has exactly the prime-factor definition, including zero. -/
theorem polynomial_gap (H : HeightInput) :
    ∃ (c : ℝ) (_h : c > 0), ∀ k : ℕ,
      Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c := by
  obtain ⟨B,hB,hb⟩ := log_lcm H (1/4) (by norm_num)
  have hL : 0 < log 2 := Real.log_pos (by norm_num)
  have den : 0 < 13 * log 2 + 4*B := by positivity
  refine ⟨log 2 / (13 * log 2 + 4*B), div_pos hL den, ?_⟩
  intro k
  let x := Nat.nth Powerful k
  let y := Nat.nth Powerful (k+1)
  let z := Nat.nth Powerful (k+2)
  have h : x < y := Nat.nth_strictMono infinitely_many (Nat.lt_succ_self _)
  have t : y < z := Nat.nth_strictMono infinitely_many (Nat.lt_succ_self _)
  have ht : 2 ≤ z-x := by omega
  have hv : 2 ≤ ((z-x : ℕ) : ℝ) := by exact_mod_cast ht
  have hp : 0 < ((z-x : ℕ) : ℝ) := by linarith
  rw [← Nat.cast_sub (show x ≤ z by omega)]
  change (x : ℝ) ^ (log 2 / (13 * log 2 + 4*B)) < ((z-x : ℕ) : ℝ)
  by_cases hx : x = 0
  · rw [hx, Nat.cast_zero, Real.zero_rpow (div_pos hL den).ne']
    simpa only [hx] using hp
  have hx' := Nat.pos_of_ne_zero hx
  have hq := q_pos h t
  have hu := Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).mpr (q_cube h t))
  rw [Nat.cast_pow, log_pow] at hu
  norm_num at hu
  have hw := hb x y z hx' h t (Nat.nth_mem_of_infinite infinitely_many _)
    (Nat.nth_mem_of_infinite infinitely_many _) (Nat.nth_mem_of_infinite infinitely_many _)
  have hh := Real.log_le_log (by norm_num) hv
  have hm : log x ≤ 12 * log ((z-x : ℕ) : ℝ) + 4*B := by linarith
  apply (log_lt_log_iff (by positivity) hp).mp
  rw [log_rpow (by positivity), div_mul_eq_mul_div]
  apply (div_lt_iff₀ den).mpr
  linarith [mul_nonneg hB (sub_nonneg.mpr hh), mul_le_mul_of_nonneg_left hm hL.le,
    mul_pos hL (hL.trans_le hh)]

end PowerGap
