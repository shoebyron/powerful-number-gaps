import SharpBridge
import P.M13580

/- This standalone file links the actual upstream proof. See VERIFICATION.md
for the replay status. Each conclusion is written out to fix the target. -/
namespace PowerGap
open w439130.w705092

theorem linked_four_points : FourPointEstimate := four_points v178587

theorem linked_height : HeightInput := from_lines v178587

theorem linked_refined (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y z : ℕ, 0 < x → x < y → y < z →
      Powerful x → Powerful y → Powerful z →
      C * ((y : ℝ)*z/x) ^ (1 - ε) ≤ (weight x y z : ℝ) :=
  refined_from_lines v178587 ε he

theorem linked_lcm (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y z : ℕ, 0 < x → x < y → y < z →
      Powerful x → Powerful y → Powerful z →
      C * (x : ℝ) ^ (1/2 - ε) ≤ (Q x y z : ℝ) :=
  lcm_from_lines v178587 ε he

theorem linked_diameter (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y z : ℕ, 0 < x → x < y → y < z →
      Powerful x → Powerful y → Powerful z →
      C * (x : ℝ) ^ (1/6 - ε) ≤ ((z-x : ℕ) : ℝ) :=
  diameter_from_lines v178587 ε he

theorem linked_polynomial_gap :
    ∃ (c : ℝ) (_h : c > 0), ∀ k : ℕ,
      Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c :=
  polynomial_gap_from_lines v178587

/- Check the exact tuple clause, the two-sided estimate in the note and
the strict gap with the catalog predicate expanded at all occurrences. -/
theorem tuple_statement (s d : ℕ) (hd : d ≤ s)
    (t : Fin d → ℤ) (hi : Function.Injective t)
    (hg : (Finset.univ.gcd fun p : Fin d × Fin d => t p.1 - t p.2) = 1)
    (i j : Fin d) :
    |(t i : ℝ) - t j| ≤ (ack 16 (s+5) : ℝ) *
      (∏ p ∈ (∏ a, ∏ b ∈ Finset.Ioi a, (t a - t b)).natAbs.primeFactors, (p : ℝ)) ^
        (1 + 1 / ((s : ℝ) + 1)) :=
  (v178587 s d hd).2.2.1 t hi hg i j

theorem combined_statement (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y z : ℕ, 0 < x → x < y → y < z →
      Powerful x → Powerful y → Powerful z →
      C * ((y : ℝ)*z/x) ^ (1 - ε) ≤ (weight x y z : ℝ) ∧
      (weight x y z : ℝ) ≤ (Q x y z : ℝ) ^ 2 := by
  obtain ⟨C,hC,h⟩ := linked_refined ε he
  refine ⟨C,hC,?_⟩
  intro x y z hx hy hz px py pz
  refine ⟨h x y z hx hy hz px py pz, ?_⟩
  have q := Nat.le_of_dvd (pow_pos (q_pos hy hz) 2) (weight_dvd hx hy hz px py pz)
  exact_mod_cast q

theorem unfolded_catalog :
    ∃ (c : ℝ) (_h : c > 0), ∀ k : ℕ,
      (Nat.nth (fun n => ∀ p ∈ n.primeFactors, p ^ 2 ∣ n) (k+2) : ℝ) -
      (Nat.nth (fun n => ∀ p ∈ n.primeFactors, p ^ 2 ∣ n) k : ℝ) >
      (Nat.nth (fun n => ∀ p ∈ n.primeFactors, p ^ 2 ∣ n) k : ℝ) ^ c :=
  linked_polynomial_gap

#check tuple_statement
#print axioms tuple_statement
#check combined_statement
#print axioms combined_statement
#check unfolded_catalog
#print axioms unfolded_catalog

#check v178587
#print axioms v178587
#check linked_four_points
#print axioms linked_four_points
#check linked_height
#print axioms linked_height
#check linked_refined
#print axioms linked_refined
#check linked_lcm
#print axioms linked_lcm
#check linked_diameter
#print axioms linked_diameter
#check linked_polynomial_gap
#print axioms linked_polynomial_gap
#check no_larger_exponent
#print axioms no_larger_exponent

end PowerGap