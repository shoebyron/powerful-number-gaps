import PowerGap.Bounds

namespace PowerGap

/- The Pell family of van Doorn, arXiv:2605.06697, Theorem 1 and §3.2.
The multiplier is (8 + 3√7)^7 in the basis 1, √343. -/
private theorem pell (N : ℕ) : ∃ u v : ℕ, N+2 < u ∧ u^2 = 343*v^2 + 2 := by
  induction N with
  | zero => exact ⟨11427, 617, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨u,v,hu,e⟩ := ih
    refine ⟨130576328*u + 2418307437*v, 7050459*u + 130576328*v, by omega, ?_⟩
    nlinarith only [e]

private theorem square_full (n : ℕ) : Powerful (n^2) := by
  intro p hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow dv) 2

theorem pell_examples (N : ℕ) :
    ∃ n : ℕ, N < n ∧ Powerful (n^2) ∧ Powerful ((n+1)^2) ∧ Powerful (n^2+4*n+2) ∧
      Q (n^2) ((n+1)^2) (n^2+4*n+2) = 4*n+2 := by
  obtain ⟨u,v,hu,e⟩ := pell N
  let n := u-2
  have un : u = n+2 := by omega
  rw [un] at e
  refine ⟨n, by omega, square_full _, square_full _, ?_, ?_⟩
  · rw [show n^2+4*n+2 = 7^3*v^2 by nlinarith]
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    rcases pr.dvd_mul.mp dv with d|d
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow d) 2).trans
        (pow_dvd_pow 7 (by decide : 2 ≤ 3))) _
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow d) 2) _
  · unfold Q
    rw [show (n+1)^2 - n^2 = 2*n+1 by rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring,
      show n^2+4*n+2 - (n+1)^2 = 2*n+1 by rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring,
      show n^2+4*n+2 - n^2 = 4*n+2 by omega]
    exact Nat.dvd_antisymm (Nat.lcm_dvd (Nat.lcm_dvd ⟨2, by ring⟩ ⟨2, by ring⟩) dvd_rfl)
      (Nat.dvd_lcm_right _ _)

open Real

theorem no_larger_exponent (ε C : ℝ) (he : 0 < ε) (hC : 0 < C) (N : ℕ) :
    ∃ x y z : ℕ, N < x ∧ x < y ∧ y < z ∧ Powerful x ∧ Powerful y ∧ Powerful z ∧
      (Q x y z : ℝ) < C * (x : ℝ) ^ (1/2 + ε) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((6 / C) ^ ε⁻¹)
  obtain ⟨n,hn,px,py,pz,hq⟩ := pell_examples (max m N)
  have hn' : N < n := (le_max_right _ _).trans_lt hn
  have pn0 : 0 < n := by omega
  have hs : n ≤ n^2 := Nat.le_self_pow (by decide) _
  refine ⟨_,_,_,hn'.trans_le hs, by nlinarith, by nlinarith,px,py,pz,?_⟩
  have h : (6/C) ^ ε⁻¹ < ((n^2 : ℕ) : ℝ) :=
    hm.trans (by exact_mod_cast ((le_max_left _ _).trans_lt hn).trans_le hs)
  have l := Real.rpow_lt_rpow (by positivity) h he
  rw [Real.rpow_inv_rpow (by positivity) he.ne'] at l
  have t := (div_lt_iff₀ hC).mp l
  rw [hq, Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow, Nat.cast_pow,
    Real.sqrt_sq (by positivity)]
  push_cast at t ⊢
  have pn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  nlinarith [mul_lt_mul_of_pos_left t (show (0 : ℝ) < n by linarith)]

end PowerGap
