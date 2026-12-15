import PowerGap.Bounds

namespace PowerGap

def common (x y z : ℕ) := Nat.gcd (Nat.gcd x y) z
def weight (x y z : ℕ) := common x y z * rad (D x y z) ^ 2

private theorem full_val {p n : ℕ} (pr : p.Prime) (hn : 0 < n) (h : Powerful n) :
    n.factorization p = 0 ∨ 2 ≤ n.factorization p := by
  by_cases e : n.factorization p = 0
  · exact Or.inl e
  exact Or.inr ((pr.pow_dvd_iff_le_factorization hn.ne').mp
    (h p (Nat.mem_primeFactors.mpr ⟨pr, Nat.dvd_of_factorization_pos e, hn.ne'⟩)))

private theorem common_pos {x y z : ℕ} (hx : 0 < x) : 0 < common x y z :=
  Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hx)

private theorem common_val {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (p : ℕ) :
    (common x y z).factorization p =
    min (min (x.factorization p) (y.factorization p)) (z.factorization p) := by
  unfold common
  rw [Nat.factorization_gcd (Nat.gcd_pos_of_pos_left _ hx).ne' hz.ne',
      Nat.factorization_gcd hx.ne' hy.ne']
  rfl

private theorem local_refined (a b c r d : ℕ)
    (ha : a = 0 ∨ 2 ≤ a) (hb : b = 0 ∨ 2 ≤ b) (hc : c = 0 ∨ 2 ≤ c)
    (hr : r ≤ 1) (hd : d = 0 → (r = 0 ∨ 0 < a+b+c) ∧
      (a = 0 ∨ b = 0) ∧ (a = 0 ∨ c = 0) ∧ (b = 0 ∨ c = 0)) :
    2 * min (min (a+b) (a+c)) (b+c) + 2*r ≤ a+b+c + (min (min a b) c + 2*d) := by
  by_cases e : d = 0
  · specialize hd e
    omega
  omega

theorem refined_budget {x y z : ℕ} (hx : 0 < x) (h : x < y) (k : y < z)
    (px : Powerful x) (py : Powerful y) (pz : Powerful z) :
    G x y z ^ 2 * R x y z ^ 2 ∣ x*y*z*weight x y z := by
  have hy := hx.trans h
  have hz := hy.trans k
  have gg := (g_pos (z := z) hx hy).ne'
  have rr : R x y z ≠ 0 := (rad_pos _).ne'
  have xy := (Nat.mul_pos hx hy).ne'
  have xz := (Nat.mul_pos hx hz).ne'
  have yz := (Nat.mul_pos hy hz).ne'
  have xyz := Nat.mul_ne_zero xy hz.ne'
  have mm := (common_pos (y := y) (z := z) hx).ne'
  have dd := (rad_pos (D x y z)).ne'
  have ww : weight x y z ≠ 0 := Nat.mul_ne_zero mm (pow_ne_zero 2 dd)
  apply (Nat.factorization_prime_le_iff_dvd
    (Nat.mul_ne_zero (pow_ne_zero 2 gg) (pow_ne_zero 2 rr)) (Nat.mul_ne_zero xyz ww)).mp
  intro p pr
  have gv : (G x y z).factorization p = min
      (min (x.factorization p + y.factorization p) (x.factorization p + z.factorization p))
      (y.factorization p + z.factorization p) := by
    unfold G
    rw [Nat.factorization_gcd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hx hy)).ne' yz,
      Nat.factorization_gcd xy xz, Nat.factorization_mul hx.ne' hy.ne',
      Nat.factorization_mul hx.ne' hz.ne', Nat.factorization_mul hy.ne' hz.ne']
    rfl
  rw [Nat.factorization_mul (pow_ne_zero 2 gg) (pow_ne_zero 2 rr), Nat.factorization_mul xyz ww]
  simp only [weight, Nat.factorization_mul mm (pow_ne_zero 2 dd), Nat.factorization_mul xy hz.ne',
    Nat.factorization_mul hx.ne' hy.ne', Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, gv, common_val hx hy hz]
  apply local_refined _ _ _ _ _ (full_val pr hx px) (full_val pr hy py) (full_val pr hz pz)
    (rad_le_one _ p)
  intro e
  have nd : ¬ p ∣ D x y z := by
    intro dvd
    have pos : 0 < D x y z := Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt h)
      (Nat.sub_pos_of_lt k)) (Nat.sub_pos_of_lt (h.trans k))
    have u := (pr.dvd_iff_one_le_factorization dd).mp
      (Finset.dvd_prod_of_mem (fun i : ℕ => i) (Nat.mem_primeFactors.mpr ⟨pr,dvd,pos.ne'⟩))
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases t : (R x y z).factorization p = 0
    · exact Or.inl t
    have dv : p ∣ x*y*z*D x y z :=
      (Nat.dvd_of_factorization_pos t).trans (Nat.prod_primeFactors_dvd _)
    have u := (pr.dvd_iff_one_le_factorization xyz).mp ((pr.dvd_mul.mp dv).resolve_right nd)
    right
    simpa only [Nat.factorization_mul xy hz.ne', Nat.factorization_mul hx.ne' hy.ne',
      Finsupp.add_apply, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using u
  · by_contra! t
    exact nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_sub
      (Nat.dvd_of_factorization_pos t.2) (Nat.dvd_of_factorization_pos t.1)) _) _)
  · by_contra! t
    exact nd (dvd_mul_of_dvd_right (Nat.dvd_sub
      (Nat.dvd_of_factorization_pos t.2) (Nat.dvd_of_factorization_pos t.1)) _)
  · by_contra! t
    exact nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_sub
      (Nat.dvd_of_factorization_pos t.2) (Nat.dvd_of_factorization_pos t.1)) _) _)

theorem weight_dvd {x y z : ℕ} (hx : 0 < x) (h : x < y) (k : y < z)
    (px : Powerful x) (py : Powerful y) (pz : Powerful z) :
    weight x y z ∣ Q x y z ^ 2 := by
  have hy := hx.trans h
  have hz := hy.trans k
  have mm := (common_pos (y := y) (z := z) hx).ne'
  have qq := (q_pos h k).ne'
  have dd := (rad_pos (D x y z)).ne'
  have v1 : y-x ∣ Q x y z := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have v2 : z-y ∣ Q x y z := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have v3 : z-x ∣ Q x y z := Nat.dvd_lcm_right _ _
  have m : common x y z ∣ Q x y z := dvd_trans (Nat.dvd_sub
    ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))) v1
  apply (Nat.factorization_prime_le_iff_dvd
    (show weight x y z ≠ 0 from Nat.mul_ne_zero mm (pow_ne_zero 2 dd)) (pow_ne_zero 2 qq)).mp
  intro p pr
  have u := (Nat.factorization_prime_le_iff_dvd mm qq).mpr m p pr
  have b := rad_le_one (D x y z) p
  have t : (rad (D x y z)).factorization p = 0 ∨ 1 ≤ (Q x y z).factorization p := by
    by_cases e : (rad (D x y z)).factorization p = 0
    · exact Or.inl e
    right
    apply (pr.dvd_iff_one_le_factorization qq).mp
    have dv : p ∣ D x y z := (Nat.dvd_of_factorization_pos e).trans (Nat.prod_primeFactors_dvd _)
    rcases pr.dvd_mul.mp dv with r|r
    · exact (pr.dvd_mul.mp r).elim (fun d => d.trans v1) (fun d => d.trans v2)
    exact r.trans v3
  have va := full_val pr hx px
  have vb := full_val pr hy py
  have vc := full_val pr hz pz
  have vm := common_val hx hy hz p
  simp only [weight, Nat.factorization_mul mm (pow_ne_zero 2 dd), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  omega

open Real

/-- The squared gap radical with its common-factor correction controls yz/x. -/
theorem refined_bound (H : HeightInput) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y z : ℕ, 0 < x → x < y → y < z →
      Powerful x → Powerful y → Powerful z →
      C * ((y : ℝ)*z/x) ^ (1 - ε) ≤ (weight x y z : ℝ) := by
  obtain ⟨B,hB,hb⟩ := H (ε/4) (by positivity)
  refine ⟨exp (-2*B), exp_pos _, ?_⟩
  intro x y z hx h k px py pz
  have hy := hx.trans h
  have hz := hy.trans k
  have hg := g_pos (z := z) hx hy
  have hr : 0 < R x y z := rad_pos _
  have hw : 0 < weight x y z := Nat.mul_pos (common_pos hx) (pow_pos (rad_pos _) _)
  have d := Nat.le_of_dvd (by positivity) (refined_budget hx h k px py pz)
  have u := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr d)
  push_cast at u
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow] at u
  norm_num at u
  have h1 := hb x y z hx h k
  have h2 := Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).mpr h.le)
  have h3 := Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).mpr k.le)
  have h4 := Real.log_nonneg (x := (G x y z : ℝ)) (by exact_mod_cast hg)
  have h5 := Real.log_nonneg (x := (R x y z : ℝ)) (by exact_mod_cast hr)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_exp, log_rpow (by positivity),
    log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  by_cases small : ε ≤ 1
  · have aux := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 - ε/2 by linarith)
    linarith [mul_nonneg (sq_nonneg ε) h5, mul_nonneg he.le hB, mul_nonneg he.le h4,
      mul_nonneg he.le (show 0 ≤ log y + log z - 2*log x by linarith)]
  · have hx' := Real.log_nonneg (x := (x : ℝ)) (by exact_mod_cast hx)
    linarith [Real.log_nonneg (x := (weight x y z : ℝ)) (by exact_mod_cast hw),
      mul_nonpos_of_nonpos_of_nonneg (show 1 - ε ≤ 0 by linarith)
        (show 0 ≤ log y + log z - log x by linarith)]

end PowerGap
