import Mathlib.Data.Nat.Squarefree
import PowerGap.Local

namespace PowerGap

/-- Mirrors Nat.Full 2 in Formal Conjectures, including zero. -/
def Powerful (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^2 ∣ n

def Q (x y z : ℕ) := Nat.lcm (Nat.lcm (y-x) (z-y)) (z-x)
def G (x y z : ℕ) := Nat.gcd (Nat.gcd (x*y) (x*z)) (y*z)
def D (x y z : ℕ) := (y-x)*(z-y)*(z-x)
def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p
def R (x y z : ℕ) := rad (x*y*z*D x y z)

theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem rad_le_one (n p : ℕ) : (rad n).factorization p ≤ 1 := by
  unfold rad
  rw [Nat.factorization_prod_apply (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  by_cases h : p ∈ n.primeFactors
  · rw [Finset.sum_eq_single_of_mem p h]
    · simp [(Nat.prime_of_mem_primeFactors h).factorization]
    · intro q hq hne
      simp [(Nat.prime_of_mem_primeFactors hq).factorization, Ne.symm hne]
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro q hq
      have hne : q ≠ p := by rintro rfl; contradiction
      simp [(Nat.prime_of_mem_primeFactors hq).factorization, Ne.symm hne]

theorem q_pos {x y z : ℕ} (h : x < y) (k : y < z) : 0 < Q x y z :=
  Nat.lcm_pos (Nat.lcm_pos (Nat.sub_pos_of_lt h) (Nat.sub_pos_of_lt k))
    (Nat.sub_pos_of_lt (lt_trans h k))

theorem g_pos {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) : 0 < G x y z :=
  Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hx hy))

private theorem val_gap {p a b q : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q ≠ 0) (h : b-a ∣ q) : min (a.factorization p) (b.factorization p) ≤ q.factorization p := by
  apply (hp.pow_dvd_iff_le_factorization hq).mp
  exact dvd_trans (Nat.dvd_sub ((hp.pow_dvd_iff_le_factorization hb).mpr (min_le_right _ _))
    ((hp.pow_dvd_iff_le_factorization ha).mpr (min_le_left _ _))) h

private theorem val_full {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (h : Powerful a) :
    a.factorization p = 0 ∨ 2 ≤ a.factorization p := by
  by_cases ht : a.factorization p = 0
  · exact Or.inl ht
  exact Or.inr ((hp.pow_dvd_iff_le_factorization ha).mp
    (h p (Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_of_factorization_pos ht,ha⟩)))

theorem radical_budget {x y z : ℕ} (hx : 0 < x) (h : x < y) (k : y < z)
    (px : Powerful x) (py : Powerful y) (pz : Powerful z) :
    G x y z ^ 2 * R x y z ^ 2 ∣ x*y*z*Q x y z ^ 2 := by
  have hy := lt_trans hx h
  have hz := lt_trans hy k
  have gg := (g_pos (z := z) hx hy).ne'
  have rr : R x y z ≠ 0 := (rad_pos _).ne'
  have qq := (q_pos h k).ne'
  have xy := (Nat.mul_pos hx hy).ne'
  have xz := (Nat.mul_pos hx hz).ne'
  have yz := (Nat.mul_pos hy hz).ne'
  have xyz := Nat.mul_ne_zero xy hz.ne'
  apply (Nat.factorization_prime_le_iff_dvd
    (Nat.mul_ne_zero (pow_ne_zero 2 gg) (pow_ne_zero 2 rr))
    (Nat.mul_ne_zero xyz (pow_ne_zero 2 qq))).mp
  intro p hp
  have u1 : G x y z ∣ x*y := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have u2 : G x y z ∣ x*z := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have u3 : G x y z ∣ y*z := Nat.gcd_dvd_right _ _
  have v1 : y-x ∣ Q x y z := dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)
  have v2 : z-y ∣ Q x y z := dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)
  have v3 : z-x ∣ Q x y z := Nat.dvd_lcm_right _ _
  have support : (R x y z).factorization p = 0 ∨
      0 < x.factorization p + y.factorization p + z.factorization p ∨ 0 < (Q x y z).factorization p := by
    by_cases hr : (R x y z).factorization p = 0
    · exact Or.inl hr
    have hh : p ∣ x*y*z*D x y z := dvd_trans (Nat.dvd_of_factorization_pos hr) (Nat.prod_primeFactors_dvd _)
    right
    rcases hp.dvd_mul.mp hh with a|a
    · left
      have t := (hp.dvd_iff_one_le_factorization xyz).mp a
      simpa only [Nat.factorization_mul xy hz.ne', Nat.factorization_mul hx.ne' hy.ne',
        Finsupp.add_apply, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using t
    · right
      apply (hp.dvd_iff_one_le_factorization qq).mp
      rcases hp.dvd_mul.mp a with b|b
      · exact (hp.dvd_mul.mp b).elim (fun t => t.trans v1) (fun t => t.trans v2)
      · exact b.trans v3
  simp only [Nat.factorization_mul (pow_ne_zero 2 gg) (pow_ne_zero 2 rr),
    Nat.factorization_mul xyz (pow_ne_zero 2 qq), Nat.factorization_mul xy hz.ne',
    Nat.factorization_mul hx.ne' hy.ne', Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul]
  apply local_budget _ _ _ _ _ _ (val_full hp hx.ne' px) (val_full hp hy.ne' py)
    (val_full hp hz.ne' pz) (rad_le_one _ p) support
  · simpa only [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply] using
      (Nat.factorization_prime_le_iff_dvd gg xy).mpr u1 p hp
  · simpa only [Nat.factorization_mul hx.ne' hz.ne', Finsupp.add_apply] using
      (Nat.factorization_prime_le_iff_dvd gg xz).mpr u2 p hp
  · simpa only [Nat.factorization_mul hy.ne' hz.ne', Finsupp.add_apply] using
      (Nat.factorization_prime_le_iff_dvd gg yz).mpr u3 p hp
  · exact val_gap hp hx.ne' hy.ne' qq v1
  · exact val_gap hp hx.ne' hz.ne' qq v3
  · exact val_gap hp hy.ne' hz.ne' qq v2

end PowerGap
