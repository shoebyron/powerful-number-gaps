import PowerGap
import Statements.SharpMordellConjecture
import P.M02339

namespace PowerGap
open SharpMordellConjecture

theorem extract_heights (h : SharpMordellConjecture.Statement) :
    Arithmetic.SmoothCurve.HeightAckermannBounds :=
  h.2.2.2.2.1.2.2.1

open w439130.w705092

/-- Apply the integer tuple component of the upstream line estimates.
The source of this premise is P.M13580, theorem v178587. -/
theorem four_points (h : v531393) : FourPointEstimate := by
  intro s hs
  exact ⟨Real.log (ack 16 (s+5) : ℝ),
    log_of_marks (e := 1 / ((s : ℝ) + 1)) (by positivity)
      (Nat.cast_nonneg _) (h s 4 hs).2.2.1⟩

theorem from_lines (h : v531393) : HeightInput :=
  height_of_four_points (four_points h)

theorem refined_from_lines (h : v531393) : type_of% (refined_bound (from_lines h)) :=
  refined_bound (from_lines h)

theorem lcm_from_lines (h : v531393) : type_of% (lcm_bound (from_lines h)) := lcm_bound (from_lines h)
theorem diameter_from_lines (h : v531393) : type_of% (diameter (from_lines h)) := diameter (from_lines h)
theorem polynomial_gap_from_lines (h : v531393) : type_of% (polynomial_gap (from_lines h)) := polynomial_gap (from_lines h)

end PowerGap
#print axioms PowerGap.extract_heights
#print axioms PowerGap.four_points
#print axioms PowerGap.from_lines
#print axioms PowerGap.refined_from_lines
#print axioms PowerGap.lcm_from_lines
#print axioms PowerGap.diameter_from_lines
#print axioms PowerGap.polynomial_gap_from_lines
#check PowerGap.four_points
#check PowerGap.lcm_from_lines
#check PowerGap.diameter_from_lines
#check PowerGap.polynomial_gap_from_lines
