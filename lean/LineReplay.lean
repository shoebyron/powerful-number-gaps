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
