import PowerGap.Bounds

namespace PowerGap
open Real

/-- Remaining geometric obligation. The constant can vary with s only. -/
def FourPointEstimate : Prop :=
  ∀ s : ℕ, 4 ≤ s → ∃ B : ℝ, ∀ x y z : ℕ, 0 < x → x < y → y < z →
    log ((y : ℝ) * z / G x y z) ≤
      (1 + 1 / ((s : ℝ) + 1)) * log (R x y z) + B

theorem height_of_four_points (H : FourPointEstimate) : HeightInput := by
  intro δ hd
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  let s := n+4
  obtain ⟨B,hB⟩ := H s (by omega)
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x y z hx h k
  have hy := hx.trans h
  have hz := hy.trans k
  have hg := g_pos (z := z) hx hy
  have hr : 0 < R x y z := rad_pos _
  have ht := hB x y z hx h k
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at ht
  have le : 1 / ((s : ℝ) + 1) ≤ δ := by
    apply (div_le_iff₀ (by positivity : 0 < (s : ℝ) + 1)).mpr
    have hl := (div_lt_iff₀ hd).mp hn
    unfold s
    push_cast
    linarith
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right le 1)
    (Real.log_nonneg (by exact_mod_cast hr))) (le_max_left _ _))

end PowerGap
