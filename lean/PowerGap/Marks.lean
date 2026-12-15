import PowerGap.Interface
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Fin.VecNotation

namespace PowerGap
open Real

/-- The integer Vandermonde product, in the order used by project 02. -/
def vand (t : Fin 4 → ℤ) := ∏ i, ∏ j ∈ Finset.Ioi i, (t i - t j)

private theorem primitive {x y z a b c : ℕ} (hg : 0 < G x y z)
    (ha : x*y = G x y z * a) (hb : x*z = G x y z * b) (hc : y*z = G x y z * c)
    (t : Fin 4 → ℤ) (t0 : t 0 = 0) (ta : t 1 = a) (tb : t 2 = b) (tc : t 3 = c) :
    (Finset.univ.gcd fun p : Fin 4 × Fin 4 => t p.1 - t p.2) = 1 := by
  let d := Finset.univ.gcd fun p : Fin 4 × Fin 4 => t p.1 - t p.2
  have hd (i : Fin 4) : (d.natAbs : ℤ) ∣ t i := by
    rw [Int.natAbs_dvd]
    have h : d ∣ t i - t 0 := Finset.gcd_dvd (Finset.mem_univ (i, 0))
    simpa [t0] using h
  have aux : G x y z * d.natAbs ∣ G x y z := by
    refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_
    · rw [ha]
      exact Nat.mul_dvd_mul_left _ (Int.natCast_dvd_natCast.mp (ta ▸ hd 1))
    · rw [hb]
      exact Nat.mul_dvd_mul_left _ (Int.natCast_dvd_natCast.mp (tb ▸ hd 2))
    · rw [hc]
      exact Nat.mul_dvd_mul_left _ (Int.natCast_dvd_natCast.mp (tc ▸ hd 3))
  have one := Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_left hg
    (show G x y z * d.natAbs ∣ G x y z * 1 by simpa using aux))
  have norm : |d| = d := by rw [Int.abs_eq_normalize]; exact Finset.normalize_gcd
  change d = 1
  rw [← norm, ← Int.natCast_natAbs, one, Nat.cast_one]

private theorem support {x y z a b c : ℕ} (hx : 0 < x) (h : x < y) (k : y < z)
    (ha : x*y = G x y z * a) (hb : x*z = G x y z * b) (hc : y*z = G x y z * c) :
    (vand ![0, (a : ℤ), b, c]).natAbs.primeFactors ⊆ (x*y*z*D x y z).primeFactors := by
  intro p hp
  obtain ⟨pr, dv, -⟩ := Nat.mem_primeFactors.mp hp
  have hy := hx.trans h
  have hz := hy.trans k
  have ne : x*y*z*D x y z ≠ 0 := by
    unfold D
    exact (Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos
      (Nat.sub_pos_of_lt h) (Nat.sub_pos_of_lt k)) (Nat.sub_pos_of_lt (h.trans k)))).ne'
  refine Nat.mem_primeFactors.mpr ⟨pr, Int.natCast_dvd_natCast.mp ?_, ne⟩
  have pp := Nat.prime_iff_prime_int.mp pr
  obtain ⟨i, -, di⟩ := (pp.dvd_finsetProd_iff _).mp (Int.natCast_dvd.mpr dv)
  obtain ⟨j, hj, dij⟩ := (pp.dvd_finsetProd_iff _).mp di
  have ij := Finset.mem_Ioi.mp hj
  apply dvd_trans (dvd_mul_of_dvd_right dij (G x y z : ℤ))
  unfold D
  push_cast [Nat.cast_sub h.le, Nat.cast_sub k.le, Nat.cast_sub (h.trans k).le]
  have ea : (G x y z : ℤ) * a = (x : ℤ)*y := by exact_mod_cast ha.symm
  have eb : (G x y z : ℤ) * b = (x : ℤ)*z := by exact_mod_cast hb.symm
  have ec : (G x y z : ℤ) * c = (y : ℤ)*z := by exact_mod_cast hc.symm
  fin_cases i <;> fin_cases j <;> first | exact absurd ij (by decide) | skip
  · change (G x y z : ℤ) * ((0 : ℤ) - a) ∣ _
    rw [mul_sub, mul_zero, ea]
    exact ⟨-(z : ℤ) * (y-x) * (z-y) * (z-x), by ring⟩
  · change (G x y z : ℤ) * ((0 : ℤ) - b) ∣ _
    rw [mul_sub, mul_zero, eb]
    exact ⟨-(y : ℤ) * (y-x) * (z-y) * (z-x), by ring⟩
  · change (G x y z : ℤ) * ((0 : ℤ) - c) ∣ _
    rw [mul_sub, mul_zero, ec]
    exact ⟨-(x : ℤ) * (y-x) * (z-y) * (z-x), by ring⟩
  · change (G x y z : ℤ) * ((a : ℤ) - b) ∣ _
    rw [mul_sub, ea, eb]
    exact ⟨-(y : ℤ) * z * (y-x) * (z-x), by ring⟩
  · change (G x y z : ℤ) * ((a : ℤ) - c) ∣ _
    rw [mul_sub, ea, ec]
    exact ⟨-(x : ℤ) * z * (y-x) * (z-y), by ring⟩
  · change (G x y z : ℤ) * ((b : ℤ) - c) ∣ _
    rw [mul_sub, eb, ec]
    exact ⟨-(x : ℤ) * y * (z-y) * (z-x), by ring⟩

/-- Primitive marks. Even primes lost on division by G cause no problem. -/
theorem marks {x y z : ℕ} (hx : 0 < x) (h : x < y) (k : y < z) :
    ∃ t : Fin 4 → ℤ, Function.Injective t ∧
      (Finset.univ.gcd fun p : Fin 4 × Fin 4 => t p.1 - t p.2) = 1 ∧
      |(t 3 : ℝ) - t 0| = (y : ℝ)*z / G x y z ∧
      (∏ p ∈ (vand t).natAbs.primeFactors, (p : ℝ)) ≤ R x y z := by
  have hy := hx.trans h
  have hz := hy.trans k
  have hg := g_pos (z := z) hx hy
  obtain ⟨a, ha⟩ : G x y z ∣ x*y := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  obtain ⟨b, hb⟩ : G x y z ∣ x*z := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨c, hc⟩ : G x y z ∣ y*z := Nat.gcd_dvd_right _ _
  have pa : 0 < a := Nat.pos_of_ne_zero fun e => by
    rw [e, mul_zero] at ha
    exact (Nat.mul_pos hx hy).ne' ha
  have ab : a < b := lt_of_mul_lt_mul_left (by rw [← ha, ← hb]; exact Nat.mul_lt_mul_of_pos_left k hx) hg.le
  have bc : b < c := lt_of_mul_lt_mul_left (by rw [← hb, ← hc]; exact Nat.mul_lt_mul_of_pos_right h hz) hg.le
  let t : Fin 4 → ℤ := ![0, (a : ℤ), b, c]
  have mono : StrictMono t := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · change (0 : ℤ) < a
      exact_mod_cast pa
    · exact Int.ofNat_lt.mpr ab
    · exact Int.ofNat_lt.mpr bc
  refine ⟨t, mono.injective, primitive hg ha hb hc t rfl rfl rfl rfl, ?_, ?_⟩
  · change |((c : ℤ) : ℝ) - ((0 : ℤ) : ℝ)| = _
    simp only [Int.cast_natCast, Int.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) c)]
    apply (eq_div_iff (by positivity : (G x y z : ℝ) ≠ 0)).mpr
    rw [mul_comm]
    exact_mod_cast hc.symm
  · unfold R rad
    rw [Nat.cast_prod]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (support hx h k ha hb hc)
      (fun _ _ => by positivity) (fun p hp _ => by exact_mod_cast Nat.pos_of_mem_primeFactors hp)

theorem log_of_marks {B e : ℝ} (he : 0 ≤ e) (hb : 0 ≤ B)
    (H : ∀ t : Fin 4 → ℤ, Function.Injective t →
      (Finset.univ.gcd fun p : Fin 4 × Fin 4 => t p.1 - t p.2) = 1 →
      ∀ i j, |(t i : ℝ) - t j| ≤ B * (∏ p ∈ (vand t).natAbs.primeFactors, (p : ℝ)) ^ (1 + e))
    (x y z : ℕ) (hx : 0 < x) (h : x < y) (k : y < z) :
    log ((y : ℝ)*z / G x y z) ≤ (1 + e) * log (R x y z) + log B := by
  obtain ⟨t, hi, hg, ht, hr⟩ := marks hx h k
  have hy := hx.trans h
  have hz := hy.trans k
  have gp := g_pos (z := z) hx hy
  have rp : 0 < R x y z := rad_pos _
  have l : (y : ℝ)*z / G x y z ≤ B * (R x y z : ℝ) ^ (1 + e) :=
    ht ▸ (H t hi hg 3 0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => by positivity) hr (by positivity)) hb)
  have bp := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) l) (by positivity)
  have u := Real.log_le_log (by positivity) l
  rwa [log_mul bp.ne' (by positivity), log_rpow (by positivity), add_comm (log B)] at u

end PowerGap
